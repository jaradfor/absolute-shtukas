import Framed
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import LineBundle

/-! The affine scheme representing the two fixed-bound maps in frames,
and Zariski cohomology in degree zero with the additive structure sheaf. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Absolute.Verified.Framed
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (n a b : ℕ) (d : R)

abbrev scheme : Scheme.{u} := Spec (CommRingCat.of (RingOf n a b d))

def toBase : scheme n a b d ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (RingOf n a b d)))

def test (c : Edge n a b d S) : Spec (CommRingCat.of S) ⟶ scheme n a b d :=
  Spec.map (CommRingCat.ofHom (classify n a b d c).toRingHom)

theorem over_base (c : Edge n a b d S) :
    test n a b d c ≫ toBase n a b d = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  unfold test toBase
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (classify n a b d c).commutes r

open TopologicalSpace

/-- The additive sheaf underlying the structure sheaf. -/
def functions (X : Scheme.{u}) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  ⟨O.presheaf, O.isSheaf⟩

attribute [local instance] HasExt.standard

def sections (X : Scheme.{u}) : Sheaf.H.{u+1} (functions X) 0 ≃+ Γ(X,⊤) :=
  Sheaf.H.equiv₀ (functions X) (show Limits.IsTerminal (⊤ : X.Opens) from Limits.isTerminalTop)

def hZero : Sheaf.H.{u+1} (functions (scheme n a b d)) 0 ≃+ RingOf n a b d :=
  (sections _).trans
    (Scheme.ΓSpecIso (CommRingCat.of (RingOf n a b d))).commRingCatIsoToRingEquiv.toAddEquiv

end Absolute.Verified.Framed
