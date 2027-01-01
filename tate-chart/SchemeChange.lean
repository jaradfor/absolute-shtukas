import LineBundle

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Absolute.Verified.Geometry
universe u
variable {R S : CommRingCat.{u}}

theorem complement {A : Type u} [CommRing A] (d : A) :
    (away (R := CommRingCat.of A) d : Set (Spec (CommRingCat.of A))) = (Set.range (leg d))ᶜ := by
  change (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum A)) =
    (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {d}))))ᶜ
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

theorem away_preimage (f : R ⟶ S) (d : R) :
    Spec.map f ⁻¹ᵁ away d = away (R := S) (f d) := by
  ext x
  rfl

theorem adj_frame (f : R ⟶ S) :
    ((pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _) (frame f).hom = unitMap f :=
  ((pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _).apply_symm_apply (unitMap f)

/-- The actual sheaf map on every open, in the two frames. -/
theorem adj_comparison (σ : R ⟶ R) (d : R) (U : (Spec R).Opens) (x : Γ(Spec R,U)) :
    (((pullbackPushforwardAdjunction (Spec.map σ)).homEquiv _ _)
      (comparison σ d)).app U x =
    algebraMap R Γ(Spec R, Spec.map σ ⁻¹ᵁ U) d * (Spec.map σ).app U x := by
  rw [comparison, Adjunction.homEquiv_naturality_right, adj_frame]
  rfl

/-- Base change of multiplication, via the canonical pullback isomorphism. -/
theorem pull_times (f : R ⟶ S) (d : R) :
    (pullback (Spec.map f)).map (times d) ≫ (frame f).hom =
      (frame f).hom ≫ times (R := S) (f d) := by
  apply ((pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, adj_frame]
  apply hom_ext
  intro U
  apply AddCommGrpCat.ext
  intro x
  exact on_coefficients f d U x

/-- Identify the incoming lines by the two induced frames. This is an
isomorphism even when f annihilates the leg. -/
def incoming (f : R ⟶ S) (σ : R ⟶ R) (τ : S ⟶ S) :
    (pullback (Spec.map f)).obj ((pullback (Spec.map σ)).obj (line R)) ≅
      (pullback (Spec.map τ)).obj (line S) :=
  (pullback (Spec.map f)).mapIso (frame σ) ≪≫ frame f ≪≫ (frame τ).symm

theorem pull_comparison (f : R ⟶ S) (σ : R ⟶ R) (τ : S ⟶ S) (d : R) :
    (pullback (Spec.map f)).map (comparison σ d) ≫ (frame f).hom =
      (incoming f σ τ).hom ≫ comparison τ (f d) := by
  simp only [comparison, Functor.map_comp, Category.assoc, pull_times, incoming,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]

theorem obstruction (σ : R ⟶ R) (d : R) (h : IsIso (comparison σ d)) : IsUnit d := by
  have hi := (isIso_comp_left_iff (frame σ).hom (times d)).mp h
  have hs := (ConcreteCategory.isIso_iff_bijective ((times d).app ⊤)).mp inferInstance
  obtain ⟨x,hx⟩ := hs.surjective (1 : Γ(Spec R,⊤))
  let y : Γ(Spec R,⊤) := x
  change algebraMap R Γ(Spec R,⊤) d * y = 1 at hx
  have hu : IsUnit ((Scheme.ΓSpecIso R).inv d) :=
    isUnit_iff_dvd_one.mpr ⟨y,hx.symm⟩
  have hunit : IsUnit ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv d)) := hu.map (Scheme.ΓSpecIso R).hom.hom
  simpa using hunit
end Absolute.Verified.Geometry
