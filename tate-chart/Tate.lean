import Comparison
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.Ring.GeomSum

/-! The cyclotomic multiplier in the Tate frame and its Frobenius translates. -/
noncomputable section
namespace Absolute.Boundary

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
local notation "W" => WittVector p R
local notation "F" => WittVector.frobenius (p := p) (R := R)

/-- Naturality of Witt Frobenius, including in characteristic zero. -/
theorem map_frob {S : Type*} [CommRing S] (f : R →+* S) (x : W) :
    WittVector.map f (F x) = WittVector.frobenius (WittVector.map f x) := by
  ext i
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius]
  simp_rw [MvPolynomial.map_aeval, funext (WittVector.map_coeff f _),
    RingHom.ext_int _ (algebraMap ℤ S), MvPolynomial.aeval_eq_eval₂Hom]

/-- The equation of the positive p-leg in coordinates. -/
def bracket (n : ℕ) (x : R) := ∑ i ∈ Finset.range n, x ^ i

@[simp] theorem map_bracket {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (x : R) :
    f (bracket n x) = bracket n (f x) := by
  simp only [bracket, map_sum, map_pow]

@[simp] theorem bracket_one (n : ℕ) : bracket n (1 : R) = n := by
  simp [bracket]

end Absolute.Boundary

open Absolute.Boundary WittVector
namespace Absolute.Verified.Tate
open Clearing
variable {A : Type*} [CommRing A]

/-- The companion in ideal coordinates is one. -/
def pair (d : A) : Pair d 0 1 A A where
  forward := d • LinearMap.id
  reverse := LinearMap.id
  forward_reverse := by simp
  reverse_forward := by simp

theorem pair_forward (d x : A) : (pair d).forward x = d * x := rfl

theorem image (d : A) : LinearMap.range (pair d).forward = Ideal.span {d} := by
  ext x
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩, fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩

variable (p : ℕ) [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
local notation "W" => WittVector p R
local notation "F" => WittVector.frobenius (p := p) (R := R)

def d (t : R) : W := bracket p (teichmuller p t)
def factor (t : R) (i : ℕ) : W := F^[i] (d p t)
def word (t : R) (i n : ℕ) : W := ∏ j ∈ Finset.range n, factor p t (i+j)

theorem word_natural (f : R →+* S) (t : R) (i n : ℕ) :
    WittVector.map f (word p t i n) = word p (f t) i n := by
  have comm : Function.Semiconj (WittVector.map (p := p) f) F WittVector.frobenius :=
    map_frob f
  simp only [word, factor, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [comm.iterate_right (i+j)]
  simp [d]

end Absolute.Verified.Tate
