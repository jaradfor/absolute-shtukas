import Legs
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A unit test using reduction modulo the coefficient radical. -/
noncomputable section
open Absolute.Boundary WittVector
namespace Absolute.Verified.Tate
variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
local notation "W" => WittVector p R
local notation "J" => Ring.jacobson R
local notation "q" => Ideal.Quotient.mk J
local notation "red" => WittVector.map (p := p) q

/-- All translates reduce to p modulo the coefficient radical. -/
theorem factor_mod_radical {t : R} (h : t - 1 ∈ J) (i : ℕ) :
    red (factor p t i) = p := by
  induction i with
  | zero =>
    have ht : q t = 1 := by
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rwa [map_sub, map_one, sub_eq_zero] at hz
    change red (d p t) = p
    simp [d, ht]
  | succ i ih => rw [factor_step, map_frob, ih, map_natCast]

variable [CharP R p]

/-- If u times p reduces to p, then u is invertible. No reducedness or
cancellation hypothesis is needed in the quotient by the Jacobson radical. -/
theorem unit_of_reduction {u : W} (h : red (u * p) = p) : IsUnit u := by
  have hp1 : ((p : W)).coeff (0 + 1) = 1 := by
    simp
  have eq : q (u.coeff 0 ^ p) = 1 := by
    rw [← mul_charP_coeff_succ, ← WittVector.map_coeff, h]
    have he := WittVector.map_coeff q (p : W) (0+1)
    rwa [map_natCast, hp1, map_one] at he
  have hu : IsUnit (u.coeff 0 ^ p) :=
    Ideal.isUnit_of_sub_one_mem_jacobson _ (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, eq, map_one, sub_self]))
  have h0 : IsUnit (u.coeff 0) := isUnit_iff_dvd_one.mpr
    ((dvd_pow_self _ hp.out.ne_zero).trans hu.dvd)
  exact (WittVector.mkUnit (A := u) h0.unit_spec.symm).isUnit

end Absolute.Verified.Tate
