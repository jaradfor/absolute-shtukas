import SchemeChange
import Legs

/-! The Witt Frobenius and the framed comparison under change of coefficients. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Absolute.Verified.Geometry
namespace Absolute.Verified.Tate
universe u
variable (p : ℕ) [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

abbrev base (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :=
  CommRingCat.of (WittVector p R)

abbrev sigma (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    base p R ⟶ base p R := CommRingCat.ofHom WittVector.frobenius

def baseMap (f : R →+* S) : base p R ⟶ base p S :=
  CommRingCat.ofHom (WittVector.map f)

theorem spatial_commutes (f : R →+* S) :
    Spec.map (baseMap p f) ≫ Spec.map (sigma p R) =
      Spec.map (sigma p S) ≫ Spec.map (baseMap p f) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (Absolute.Boundary.map_frob f)

theorem chart_change (f : R →+* S) (t : R) :
    Spec.map (baseMap p f) ⁻¹ᵁ away (R := base p R) (d p t) =
        away (R := base p S) (d p (f t)) ∧
    (Scheme.Modules.pullback (Spec.map (baseMap p f))).map (comparison (sigma p R) (d p t)) ≫
        (frame (baseMap p f)).hom =
      (incoming (baseMap p f) (sigma p R) (sigma p S)).hom ≫
        comparison (sigma p S) (d p (f t)) := by
  have h : baseMap p f (d p t) = d p (f t) := by
    change WittVector.map f (d p t) = _
    simp [d]
  rw [away_preimage, pull_comparison, h]
  exact ⟨rfl,rfl⟩

end Absolute.Verified.Tate
