import Moduli
import Tate

/-! A global degree-zero class distinguishes the Tate coefficient from
the unit coefficient on the framed edge scheme, including over the leg. -/
noncomputable section
open Absolute.Manuscripts ReturnTest CategoryTheory
namespace Absolute.Verified.Framed
universe u
variable {R : Type u} [CommRing R] (d : R)

def tatePoint : Edge 1 0 1 d R where
  forward := d • LinearMap.id
  reverse := LinearMap.id
  forward_reverse := by simp
  reverse_forward := by simp

def unitPoint : Edge 1 0 1 d R where
  forward := LinearMap.id
  reverse := d • LinearMap.id
  forward_reverse := by simp
  reverse_forward := by simp

theorem same_tate (v : Frame R 1) :
    (tatePoint d).forward v 0 = (Tate.pair d).forward (v 0) ∧
    (tatePoint d).reverse v 0 = (Tate.pair d).reverse (v 0) := ⟨rfl,rfl⟩

attribute [local instance] HasExt.standard

abbrev H0 := Sheaf.H.{u+1} (functions (scheme 1 0 1 d)) 0

def coefficient : H0 d :=
  (hZero 1 0 1 d).symm (Ideal.Quotient.mk _ (MvPolynomial.X (false,0,0)))

def value (c : Edge 1 0 1 d R) (v : H0 d) : R :=
  classify 1 0 1 d c (hZero 1 0 1 d v)

theorem evaluation (c : Edge 1 0 1 d R) :
    value d c (coefficient d) = LinearMap.toMatrix' c.forward 0 0 := by
  rw [value, coefficient, AddEquiv.apply_symm_apply]
  exact MvPolynomial.aeval_X (R := R) (entries 1 0 1 d c) (false,0,0)

theorem detects (hn : ¬IsUnit d) :
    value d (tatePoint d) (coefficient d) = d ∧
    value d (unitPoint d) (coefficient d) = 1 ∧
    value d (tatePoint d) (coefficient d) ≠ value d (unitPoint d) (coefficient d) := by
  have h : d ≠ 1 := by rintro rfl; exact hn isUnit_one
  simp [evaluation,tatePoint,unitPoint,h]

end Absolute.Verified.Framed
