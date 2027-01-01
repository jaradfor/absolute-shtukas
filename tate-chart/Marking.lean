import Tilt
import OneChart

/-! On the original §16 chart take the actual Fontaine homomorphism.
Compare the scheme maps and comparison images, including translated legs.
All geometry in this file is affine scheme geometry. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Absolute.Verified.Geometry
namespace Absolute.Verified.Tate
universe u
variable (p : ℕ) [hp : Fact p.Prime]

section Transport
variable {R B : Type u} [CommRing R] [CommRing B] [CharP R p] [PerfectRing R p]
local notation "W" => WittVector p R
local notation "F" => WittVector.frobeniusEquiv p R

/-- Pulling a divisor along Frobenius transports its evaluation by the
inverse ring automorphism. -/
def shifted (θ : W →+* B) : ℕ → W →+* B
  | 0 => θ
  | i+1 => (shifted θ i).comp (F).symm.toRingHom

theorem shifted_kernel {θ : W →+* B} {t : R}
    (hk : RingHom.ker θ = Ideal.span {d p t}) (i : ℕ) :
    RingHom.ker (shifted p θ i) = Ideal.span {factor p t i} := by
  induction i with
  | zero => exact hk
  | succ i ih =>
    ext x
    change (F).symm x ∈ RingHom.ker (shifted p θ i) ↔ x ∈ Ideal.span {factor p t (i+1)}
    rw [ih, Ideal.mem_span_singleton, Ideal.mem_span_singleton, factor_step,
      ← map_dvd_iff (F), RingEquiv.apply_symm_apply]
    rfl

theorem shifted_surjective {θ : W →+* B} (hs : Function.Surjective θ) (i : ℕ) :
    Function.Surjective (shifted p θ i) := by
  induction i with
  | zero => exact hs
  | succ i ih => exact ih.comp (F).symm.surjective

omit [CharP R p] [PerfectRing R p] in
/-- Literal identification of both the quotient and its map into the
original scheme. This retains the scheme structure of the leg. -/
theorem same_leg {θ : W →+* B} {x : W} (hs : Function.Surjective θ)
    (hk : RingHom.ker θ = Ideal.span {x}) :
    ∃ e : (W ⧸ Ideal.span {x}) ≃+* B,
      (∀ w, e (Ideal.Quotient.mk _ w) = θ w) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ leg x =
        Spec.map (CommRingCat.ofHom θ) := by
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  have he (w : W) : e (Ideal.Quotient.mk _ w) = θ w := by
    simp [e, Ideal.quotEquivOfEq_mk]
  refine ⟨e,he,?_⟩
  rw [leg, ← Spec.map_comp]
  congr 1

end Transport

section Fontaine
variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
  [Fact (¬IsUnit (p : O))] [IsAdicComplete (Ideal.span {(p : O)}) O]
local notation "T" => PreTilt O p
local notation "W" => WittVector p T
local notation "θ" => WittVector.fontaineTheta O p
variable (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n)
local notation "t" => rootParameter p z hz

theorem fontaine_kernel (hζ : IsPrimitiveRoot (z 0) p) :
    t - 1 ≠ 0 ∧ ¬IsUnit (t - 1) ∧ RingHom.ker θ = Ideal.span {d p t} := by
  have := tilt_domain p (O := O)
  have := tilt_valuation p (O := O)
  exact kernel_from_root p θ («t» := t) (by rw [root_evaluation]; exact hζ)

/-- The integral coordinate ring of each translated divisor recovers O.
All comparison maps are the very same ones used for the Tate chart. -/
theorem fontaine_legs (hζ : IsPrimitiveRoot (z 0) p)
    (hF : Function.Surjective (frobenius (ModP O p) p)) (i : ℕ) :
    let δ := factor p t i
    let f := shifted p θ i
    LinearMap.range (pair δ).forward = RingHom.ker f ∧
    IsClosedImmersion (Spec.map (CommRingCat.ofHom f)) ∧
    (∃ e : (W ⧸ Ideal.span {δ}) ≃+* O,
      (∀ w, e (Ideal.Quotient.mk _ w) = f w) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ leg δ = Spec.map (CommRingCat.ofHom f)) ∧
    (away (R := base p T) δ : Set (Spec (base p T))) =
      (Set.range (Spec.map (CommRingCat.ofHom f)))ᶜ ∧
    IsIso ((Scheme.Modules.restrictFunctor (away (R := base p T) δ).ι).map
      (comparison (sigma p T) δ)) ∧ ¬IsIso (comparison (sigma p T) δ) := by
  have := tilt_domain p (O := O)
  obtain ⟨ht,hn,hk⟩ := fontaine_kernel p z hz hζ
  have hi := shifted_kernel p hk i
  have hs := shifted_surjective p («θ» := θ) (surjective_fontaineTheta hF) i
  refine ⟨(image _).trans hi.symm, IsClosedImmersion.spec_of_surjective _ hs,
    same_leg p hs hi, ?_, off_leg _ _, ?_⟩
  · change (PrimeSpectrum.basicOpen (factor p t i) : Set (PrimeSpectrum W)) =
      (Set.range (PrimeSpectrum.comap (shifted p θ i)))ᶜ
    rw [range_comap_of_surjective _ _ hs, hi, PrimeSpectrum.zeroLocus_span,
        PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  · exact fun he => (cartier p ht hn i).2 (obstruction (sigma p T) _ he)

end Fontaine

/-- An affine mixed-characteristic chart cannot project as a scheme
to an affine characteristic-p base. -/
theorem no_scheme_projection (R S : Type u) [CommRing R] [Nontrivial R] [CharP R p]
    [CommRing S] [CharP S p] :
    ¬Nonempty (Spec (base p R) ⟶ Spec (CommRingCat.of S)) := by
  rintro ⟨f⟩
  let g : S →+* WittVector p R :=
    ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (base p R)).hom).hom
  have h : (p : WittVector p R) = 0 := by
    rw [← map_natCast g, CharP.cast_eq_zero S p, map_zero]
  have h1 := congrArg (fun w : WittVector p R => w.coeff 1) h
  simp at h1

end Absolute.Verified.Tate
