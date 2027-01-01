import PadicTest
import ThetaChange
import Observable

/-! A single geometric test of the five rows. The marking, open condition,
map of bundles and degree-zero calculation use exactly the same multiplier.
The last assertion concerns the framed comparison problem only. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Absolute.Verified.Geometry
open AlgebraicGeometry.Scheme.Modules
namespace Absolute.Verified.Tate
universe u

/-- Exhibit the rank-one frame as a free module sheaf on a singleton. -/
def rankOne (A : CommRingCat.{u}) :
    line A ≅ SheafOfModules.free (R := (Spec A).ringCatSheaf) (PUnit.{u+1}) :=
  (Limits.coproductUniqueIso (fun _ : PUnit.{u+1} => line A)).symm

variable (p : ℕ) [hp : Fact p.Prime]
section Maps
variable {O P : Type u} [CommRing O] [CommRing P]
  [Fact (¬IsUnit (p : O))] [Fact (¬IsUnit (p : P))]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : P)}) P]

theorem marking_square (f : O →+* P) (i : ℕ) :
    Spec.map (CommRingCat.ofHom f) ≫
        Spec.map (CommRingCat.ofHom (shifted p (WittVector.fontaineTheta O p) i)) =
      Spec.map (CommRingCat.ofHom (shifted p (WittVector.fontaineTheta P p) i)) ≫
        Spec.map (baseMap p (tiltMap p f)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (shifted_natural p f i)

end Maps

open Framed
attribute [local instance] HasExt.standard

theorem marked_values {A B : Type u} [CommRing A] [CommRing B] {δ : A}
    (f : A →+* B) (hu : ¬ IsUnit δ) (he : LinearMap.range (pair δ).forward = RingHom.ker f) :
    f (value δ (tatePoint δ) (coefficient δ)) = 0 ∧
    f (value δ (unitPoint δ) (coefficient δ)) = 1 := by
  obtain ⟨ht,ho,_⟩ := detects δ hu
  rw [ht, ho, map_one, ← RingHom.mem_ker, ← he, image]
  exact ⟨Ideal.subset_span (Set.mem_singleton _),rfl⟩

section Test
variable (O : Type u) [CommRing O] [Fact (¬IsUnit (p : O))]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
local notation "T" => PreTilt O p
local notation "W" => WittVector p T
local notation "Θ" => WittVector.fontaineTheta O p

/-- An integral affine calculation, without an assertion about the analytic
graph or a moduli space of unframed shtukas. -/
def ChartStatement : Prop :=
  Nonempty (line (base p T) ≅ SheafOfModules.free
    (R := (Spec (base p T)).ringCatSheaf) (PUnit.{u+1})) ∧
  ∃ z : ℕ → O, ∃ hz : ∀ n, z (n+1)^p = z n, IsPrimitiveRoot (z 0) p ∧
    ∀ i : ℕ, let δ := factor p (rootParameter p z hz) i
             let f := shifted p Θ i
             IsRegular δ ∧ ¬IsUnit δ ∧
             LinearMap.range (pair δ).forward = RingHom.ker f ∧
             IsClosedImmersion (Spec.map (CommRingCat.ofHom f)) ∧
             (∃ e : (W ⧸ Ideal.span {δ}) ≃+* O,
               (∀ w, e (Ideal.Quotient.mk _ w) = f w) ∧
               Spec.map (CommRingCat.ofHom e.toRingHom) ≫ leg δ = Spec.map (CommRingCat.ofHom f)) ∧
             (∀ V : (Spec (base p T)).Opens,
               IsIso ((restrictFunctor V.ι).map (comparison (sigma p T) δ)) ↔
                 (V : Set (Spec (base p T))) ⊆ (Set.range (Spec.map (CommRingCat.ofHom f)))ᶜ) ∧
             (∀ (P : Type u) [CommRing P] [Fact (¬IsUnit (p : P))]
                 [IsAdicComplete (Ideal.span {(p : P)}) P] (g : O →+* P),
               g.comp f = (shifted p (WittVector.fontaineTheta P p) i).comp
                 (WittVector.map (tiltMap p g))) ∧
             (∀ (S : Type u) [CommRing S] [Algebra W S],
               Nonempty ((RingOf 1 0 1 δ →ₐ[W] S) ≃ Edge 1 0 1 δ S)) ∧
             Nonempty (H0 δ ≃+ RingOf 1 0 1 δ) ∧
             f (value δ (tatePoint δ) (coefficient δ)) = 0 ∧
             f (value δ (unitPoint δ) (coefficient δ)) = 1

variable [IsDomain O] [CharZero O] [ValuationRing O]
  (K : Type*) [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K]
include K in
theorem chart_of_geometric : ChartStatement p O := by
  obtain ⟨z,hz,hζ,h⟩ := geometric_leg p O K
  refine ⟨⟨rankOne _⟩,z,hz,hζ,fun i => ?_⟩
  obtain ⟨hr,hu,he,hc,hq,ho⟩ := h i
  exact ⟨hr,hu,he,hc,hq,ho,fun _ _ _ _ g => shifted_natural p g i,
    fun S _ _ => ⟨represents 1 0 1 _ S⟩,⟨hZero 1 0 1 _⟩,marked_values _ hu he⟩

end Test

local instance cpFact : Fact (¬IsUnit (p : 𝓞_ℂ_[p])) := ⟨cp_nonunit p⟩
attribute [local instance] cp_complete

/-- No choices, root systems or completeness assumptions are required of
the caller. The only parameter is a prime. -/
theorem cp_table : ChartStatement p 𝓞_ℂ_[p] :=
  chart_of_geometric p 𝓞_ℂ_[p] ℂ_[p]

end Absolute.Verified.Tate
