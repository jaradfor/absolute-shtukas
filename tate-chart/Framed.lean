import Comparison
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! An affine moduli problem for a single framed edge in I §11. Fix the
leg, rank and the two bounds. Both frames are retained. The base can be
any algebra, including a nonreduced test. -/
noncomputable section
open MvPolynomial ReturnTest Absolute.Manuscripts
namespace Absolute.Verified.Framed
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]

abbrev Index (n : ℕ) := Bool × Fin n × Fin n
abbrev Poly (R : Type*) [CommRing R] (n : ℕ) := MvPolynomial (Index n) R
abbrev Edge (n a b : ℕ) (d : R) (S : Type*) [CommRing S] [Algebra R S] :=
  I.BoundedComparison (Incoming := Frame S n) (Old := Frame S n) (algebraMap R S d) a b

variable (n a b : ℕ) (d : R)

def coord (s : Bool) : Matrix (Fin n) (Fin n) (Poly R n) :=
  Matrix.of (fun i j => X (s,i,j))

def rel (v : Index n) : Poly R n :=
  let E : Matrix (Fin n) (Fin n) (Poly R n) := (C (d^(a+b)) : Poly R n) • 1
  (coord (R := R) n v.1 * coord (R := R) n (!v.1) - E) v.2.1 v.2.2

def equations : Ideal (Poly R n) := Ideal.span (Set.range (rel n a b d))
abbrev RingOf := Poly R n ⧸ equations n a b d

def read (f : Poly R n →ₐ[R] S) (s : Bool) : Matrix (Fin n) (Fin n) S :=
  (coord n s).map f

theorem solve (f : Poly R n →ₐ[R] S) :
    (∀ x ∈ equations n a b d, f x = 0) ↔
    ∀ s, read n f s * read n f (!s) = (algebraMap R S d)^(a+b) • 1 := by
  have he (v : Index n) : f (rel n a b d v) =
      ((read n f v.1 * read n f (!v.1)) - (algebraMap R S d)^(a+b) • 1) v.2.1 v.2.2 := by
    have h := Matrix.map_mul (L := coord (R := R) n v.1) (M := coord n (!v.1)) (f := f)
    unfold rel read
    rw [← h, Matrix.sub_apply, map_sub, Matrix.sub_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    simp [Matrix.one_apply, apply_ite f]
  constructor
  · intro hf s
    apply sub_eq_zero.mp
    ext i j
    exact (he (s,i,j)).symm.trans (hf _ (Ideal.subset_span ⟨(s,i,j),rfl⟩))
  · intro hf
    change equations n a b d ≤ RingHom.ker f.toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change f _ = 0
    rw [he,hf,sub_self,Matrix.zero_apply]

def entries (c : Edge n a b d S) (v : Index n) : S :=
  (LinearMap.toMatrix' (if v.1 then c.reverse else c.forward)) v.2.1 v.2.2

theorem read_entries (c : Edge n a b d S) (s : Bool) :
    read n (R := R) (aeval (entries n a b d c)) s =
      LinearMap.toMatrix' (if s then c.reverse else c.forward) := by
  ext i j
  exact aeval_X (R := R) (entries n a b d c) (s,i,j)

def classify (c : Edge n a b d S) : RingOf n a b d →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval (entries n a b d c)) (by
    apply (solve n a b d _).mpr
    intro s
    rw [read_entries,read_entries,← LinearMap.toMatrix'_comp]
    cases s <;> simp [c.forward_reverse,c.reverse_forward])

def liftPoint (f : RingOf n a b d →ₐ[R] S) : Poly R n →ₐ[R] S :=
  f.comp (Ideal.Quotient.mkₐ R _)

theorem satisfies (f : RingOf n a b d →ₐ[R] S) (s : Bool) :
    read n (liftPoint n a b d f) s * read n (liftPoint n a b d f) (!s) =
      (algebraMap R S d)^(a+b) • 1 := by
  apply (solve n a b d _).mp _ s
  intro x hx
  change f (Ideal.Quotient.mk _ x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

def point (f : RingOf n a b d →ₐ[R] S) : Edge n a b d S where
  forward := Matrix.toLin' (read n (liftPoint n a b d f) false)
  reverse := Matrix.toLin' (read n (liftPoint n a b d f) true)
  forward_reverse := by
    have h := satisfies n a b d f false
    simp only [Bool.not_false] at h
    rw [← Matrix.toLin'_mul, h, map_smul,Matrix.toLin'_one]
  reverse_forward := by
    have h := satisfies n a b d f true
    simp only [Bool.not_true] at h
    rw [← Matrix.toLin'_mul, h, map_smul,Matrix.toLin'_one]

/-- An isomorphism on points for every test algebra, with explicit inverse. -/
def represents (S : Type*) [CommRing S] [Algebra R S] :
    (RingOf n a b d →ₐ[R] S) ≃ Edge n a b d S where
  toFun := point n a b d
  invFun := classify n a b d
  left_inv f := by
    apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    rintro ⟨s,i,j⟩
    change aeval (entries n a b d (point n a b d f)) (X (s,i,j)) =
      liftPoint n a b d f (X (s,i,j))
    rw [aeval_X]
    cases s <;> simp [entries,point,read,coord]
  right_inv c := by
    have h : liftPoint n a b d (classify n a b d c) = aeval (entries n a b d c) := rfl
    cases c
    simp [point,h,read_entries]

theorem natural (f : RingOf n a b d →ₐ[R] S) (g : S →ₐ[R] T) (v : Index n) :
    entries n a b d (point n a b d (g.comp f)) v = g (entries n a b d (point n a b d f) v) := by
  rcases v with ⟨s,i,j⟩
  cases s <;> simp [entries,point,read,coord,liftPoint]

end Absolute.Verified.Framed
