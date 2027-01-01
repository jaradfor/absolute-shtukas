import Marking
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Supply the roots on the algebraically closed test and identify the
largest open of invertibility, even for the original sheaf comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Absolute.Verified.Geometry
open AlgebraicGeometry.Scheme.Modules
namespace Absolute.Verified.Tate
universe u v
section Open
variable {A : CommRingCat.{u}}

/-- Test a restriction on sections, keeping the ambient module abstract. -/
theorem restriction_test {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N) (V : X.Opens) :
    IsIso ((restrictFunctor V.ι).map g) ↔ ∀ U ≤ V, IsIso (g.app U) := by
  rw [Hom.isIso_iff_isIso_app]
  constructor
  · intro h U hU
    have hi : IsIso (g.app (V.ι ''ᵁ (V.ι ⁻¹ᵁ U))) := h _
    have he : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
      ext x
      change x ∈ V.ι '' (V.ι ⁻¹' (U : Set X)) ↔ x ∈ U
      rw [Set.image_preimage_eq_inter_range, V.range_ι]
      exact ⟨fun a => a.1,fun a => ⟨a,hU a⟩⟩
    exact Eq.mp (congrArg (fun W : X.Opens => IsIso (g.app W)) he) hi
  · exact fun h U => h _ (V.ι_image_le U)

theorem unit_on_open (x : A) (V : (Spec A).Opens) (ha : IsIso ((times x).app V)) :
    IsUnit (algebraMap A Γ(Spec A,V) x) := by
  obtain ⟨s,hs⟩ := ((ConcreteCategory.isIso_iff_bijective ((times x).app V)).mp ha).surjective
    (1 : Γ(Spec A,V))
  let r : Γ(Spec A,V) := s
  change algebraMap A Γ(Spec A,V) x * r = 1 at hs
  exact isUnit_iff_dvd_one.mpr ⟨r,hs.symm⟩

theorem open_le (x : A) (V : (Spec A).Opens)
    (hu : IsUnit (algebraMap A Γ(Spec A,V) x)) : V ≤ away x := by
  change IsUnit ((Spec A).presheaf.map V.leTop.op ((Scheme.ΓSpecIso A).inv x)) at hu
  have he := (Spec A).basicOpen_of_isUnit hu
  rw [Scheme.basicOpen_res, basicOpen_eq_of_affine] at he
  exact inf_eq_left.mp he

theorem exact_open (σ : A ⟶ A) (x : A) (V : (Spec A).Opens) :
    IsIso ((restrictFunctor V.ι).map (comparison σ x)) ↔ V ≤ away x := by
  rw [comparison, Functor.map_comp, isIso_comp_left_iff, restriction_test]
  exact ⟨fun h => open_le x V (unit_on_open x V (h V le_rfl)),
    fun h U hi => on_units x U (hi.trans h)⟩
end Open

variable (p : ℕ) [hp : Fact p.Prime]
variable (O : Type u) [CommRing O] [IsDomain O] [ValuationRing O]
  (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K]
include K

theorem pth_roots (a : O) : ∃ b : O, b^p = a := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap O K a) hp.out.pos
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := O)
    (x := r) hp.out.pos (by rw [hr]; exact isIntegral_algebraMap)
  refine ⟨b,IsFractionRing.injective O K ?_⟩
  rw [map_pow,hb,hr]

theorem compatible_roots [CharZero K] :
    ∃ z : ℕ → O, (∀ n, z (n+1)^p = z n) ∧ IsPrimitiveRoot (z 0) p := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p K)
    (Polynomial.degree_cyclotomic_pos p K hp.out.pos).ne'
  have hζ := (Polynomial.isRoot_cyclotomic_iff_charZero hp.out.pos).mp ha
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := O)
    (x := a) hp.out.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  choose g hg using pth_roots p O K
  refine ⟨fun n => g^[n] b,fun n => ?_,?_⟩
  · change (g^[n+1] b)^p = g^[n] b
    rw [Function.iterate_succ_apply', hg]
  · change IsPrimitiveRoot b p
    apply IsPrimitiveRoot.of_map_of_injective _ (IsFractionRing.injective O K)
    rwa [hb]

variable [Fact (¬IsUnit (p : O))]

theorem modp_surjective : Function.Surjective (frobenius (ModP O p) p) := by
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := pth_roots p O K a
  exact ⟨Ideal.Quotient.mk _ b, (map_pow (Ideal.Quotient.mk _) b p).symm.trans
    (congrArg (Ideal.Quotient.mk _) hb)⟩

variable [CharZero O] [IsAdicComplete (Ideal.span {(p : O)}) O]
local notation "T" => PreTilt O p
local notation "W" => WittVector p T
local notation "Θ" => WittVector.fontaineTheta O p

omit K in
theorem independent_of_roots {z z' : ℕ → O} (hz : ∀ n, z (n+1)^p = z n)
    (hz' : ∀ n, z' (n+1)^p = z' n)
    (hζ : IsPrimitiveRoot (z 0) p) (hζ' : IsPrimitiveRoot (z' 0) p) (i : ℕ) :
    Ideal.span {factor p (rootParameter p z hz) i} =
      Ideal.span {factor p (rootParameter p z' hz') i} :=
  (shifted_kernel p (fontaine_kernel p z hz hζ).2.2 i).symm.trans
    (shifted_kernel p (fontaine_kernel p z' hz' hζ').2.2 i)

/-- The chosen geometric setting supplies its own witnesses. Every
translate has its own evaluation on the same O. The isomorphism locus
is exactly the complement of that evaluation's image. -/
theorem geometric_leg [CharZero K] :
    ∃ z : ℕ → O, ∃ hz : ∀ n, z (n+1)^p = z n, IsPrimitiveRoot (z 0) p ∧
      ∀ i : ℕ, let δ := factor p (rootParameter p z hz) i
               let f := shifted p Θ i
               IsRegular δ ∧ ¬ IsUnit δ ∧
               LinearMap.range (pair δ).forward = RingHom.ker f ∧
               IsClosedImmersion (Spec.map (CommRingCat.ofHom f)) ∧
               (∃ e : (W ⧸ Ideal.span {δ}) ≃+* O,
                  (∀ w, e (Ideal.Quotient.mk _ w) = f w) ∧
                  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ leg δ =
                    Spec.map (CommRingCat.ofHom f)) ∧
               ∀ V : (Spec (base p T)).Opens,
                 IsIso ((restrictFunctor V.ι).map (comparison (sigma p T) δ)) ↔
                   (V : Set (Spec (base p T))) ⊆
                     (Set.range (Spec.map (CommRingCat.ofHom f)))ᶜ := by
  have := tilt_domain p (O := O)
  obtain ⟨z,hz,hζ⟩ := compatible_roots p O K
  refine ⟨z,hz,hζ,fun i => ?_⟩
  obtain ⟨ht,hn,_⟩ := fontaine_kernel p z hz hζ
  obtain ⟨hr,hu⟩ := cartier p ht hn i
  obtain ⟨he,hc,hq,ho,_⟩ := fontaine_legs p z hz hζ (modp_surjective p O K) i
  refine ⟨hr,hu,he,hc,hq,fun V => ?_⟩
  rw [← ho]
  exact exact_open _ _ V

end Absolute.Verified.Tate
