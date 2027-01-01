import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Volume I §11 in a Tate frame. All sheaves, pullbacks, closed immersions
and open restrictions here are objects and functors of mathlib's scheme API. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Absolute.Verified.Geometry
universe u
variable {R S : CommRingCat.{u}}

abbrev line (R : CommRingCat.{u}) : (Spec R).Modules :=
  SheafOfModules.unit (Spec R).ringCatSheaf

def leg {R : Type u} [CommRing R] (d : R) :
    Spec (CommRingCat.of (R ⧸ Ideal.span {d})) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

theorem leg_closed {R : Type u} [CommRing R] (d : R) : IsClosedImmersion (leg d) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

abbrev away (d : R) : (Spec R).Opens := PrimeSpectrum.basicOpen d

def unitMap (f : R ⟶ S) : line R ⟶ (pushforward (Spec.map f)).obj (line S) :=
  SheafOfModules.unitToPushforwardObjUnit (Spec.map f).toRingCatSheafHom

/-- The canonical identification of the pullback of the framed line. -/
def frame (f : R ⟶ S) : (pullback (Spec.map f)).obj (line R) ≅ line S := by
  have : (SheafOfModules.pushforward.{u} (Spec.map f).toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction (Spec.map f)).isRightAdjoint
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit (Spec.map f).toRingCatSheafHom)
  exact ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- Multiplication by the equation in the old frame, on all opens. -/
def times (d : R) : line R ⟶ line R where
  val.app U := ModuleCat.ofHom
    (LinearMap.mul Γ(Spec R, U.unop) Γ(Spec R, U.unop) (algebraMap R Γ(Spec R, U.unop) d))
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((line R).map_smul_Spec i d x).symm

theorem times_app (d : R) (U : (Spec R).Opens) (x : Γ(line R, U)) :
    (times d).app U x = d • x := rfl

/-- This is a morphism from the actual pullback by Spec σ. -/
def comparison (σ : R ⟶ R) (d : R) :
    (pullback (Spec.map σ)).obj (line R) ⟶ line R :=
  (frame σ).hom ≫ times d

theorem on_units (d : R) (U : (Spec R).Opens) (hU : U ≤ away d) :
    IsIso ((times d).app U) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have h := (line R).isUnit_algebraMap_end_of_le_basicOpen d hU
  rw [Module.End.isUnit_iff] at h
  exact h

private theorem restriction {X : Scheme.{u}} (V : X.Opens) {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ U : X.Opens, U ≤ V → IsIso (g.app U)) :
    IsIso ((restrictFunctor V.ι).map g) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro U
  have le : V.ι ''ᵁ U ≤ V := by simpa using V.ι.image_mono (show U ≤ ⊤ from le_top)
  exact h (V.ι ''ᵁ U) le

theorem off_leg (σ : R ⟶ R) (d : R) :
    IsIso ((restrictFunctor (away d).ι).map (comparison σ d)) := by
  have hi := restriction (away d) (times d) (on_units d)
  rw [comparison, Functor.map_comp]
  infer_instance

def offLegIso (σ : R ⟶ R) (d : R) :
    ((pullback (Spec.map σ)).obj (line R)).restrict (away d).ι ≅
      (line R).restrict (away d).ι := by
  letI := off_leg σ d
  exact asIso ((restrictFunctor (away d).ι).map (comparison σ d))

theorem on_coefficients (f : R ⟶ S) (d : R) (U : (Spec R).Opens)
    (x : Γ(Spec R, U)) :
    (Spec.map f).app U (algebraMap R Γ(Spec R, U) d * x) =
      algebraMap S Γ(Spec S, (Spec.map f) ⁻¹ᵁ U) (f d) * (Spec.map f).app U x := by
  rw [map_mul]
  congr 1
  have h := Scheme.ΓSpecIso_inv_naturality f
  have q := (Spec.map f).naturality U.leTop.op
  have he := congrArg (fun k : R ⟶ Γ(Spec S, (Spec.map f) ⁻¹ᵁ U) => k d)
    (show (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op ≫ (Spec.map f).app U =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map ((Spec.map f) ⁻¹ᵁ U).leTop.op by
      rw [q, ← Category.assoc f, h]
      rfl)
  exact he

end Absolute.Verified.Geometry
