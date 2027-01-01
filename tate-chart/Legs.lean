import Tate
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Regularity and noninvertibility of the translated multiplier. -/
noncomputable section
open Absolute.Boundary WittVector
namespace Absolute.Verified.Tate
variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
local notation "W" => WittVector p R
local notation "F" => WittVector.frobenius (p := p) (R := R)
local notation "c" => WittVector.constantCoeff (p := p) (R := R)

variable [IsDomain R]

theorem reduction {t : R} (ht : t - 1 ≠ 0) : c (d p t) = (t - 1)^(p-1) := by
  rw [d,map_bracket,constantCoeff_apply,teichmuller_coeff_zero]
  apply mul_left_cancel₀ ht
  rw [bracket, mul_geom_sum, ← pow_succ', Nat.sub_add_cancel hp.out.pos, sub_pow_char, one_pow]

omit [CharP R p] [IsDomain R] in
theorem factor_step (t : R) (i : ℕ) : factor p t (i+1) = F (factor p t i) :=
  Function.iterate_succ_apply' _ _ _

theorem proper {t : R} (ht : t - 1 ≠ 0) (hn : ¬IsUnit (t - 1)) (i : ℕ) :
    c (factor p t i) ≠ 0 ∧ ¬ IsUnit (c (factor p t i)) := by
  induction i with
  | zero =>
    change c (d p t) ≠ 0 ∧ ¬ IsUnit (c (d p t))
    rw [reduction p ht]
    exact ⟨pow_ne_zero _ ht, fun h => hn (isUnit_iff_dvd_one.mpr
      ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.out.one_lt)).trans h.dvd))⟩
  | succ i h =>
    rw [factor_step, show c (F (factor p t i)) = c (factor p t i)^p from
      coeff_frobenius_charP p _ 0]
    exact ⟨pow_ne_zero _ h.1, fun hu => h.2 (isUnit_iff_dvd_one.mpr
      ((dvd_pow_self _ hp.out.ne_zero).trans hu.dvd))⟩

theorem cartier {t : R} (ht : t - 1 ≠ 0) (hn : ¬IsUnit (t - 1)) (i : ℕ) :
    IsRegular (factor p t i) ∧ ¬ IsUnit (factor p t i) := by
  obtain ⟨h,k⟩ := proper p ht hn i
  refine ⟨isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero ?_),
    fun hu => k (hu.map c)⟩
  intro hz
  exact h (hz ▸ map_zero c)

end Absolute.Verified.Tate
