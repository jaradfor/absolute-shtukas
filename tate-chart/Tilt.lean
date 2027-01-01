import Kernel

/-! Derive divisibility in the pretilt from divisibility in the original
valuation domain. Take the exact sequence of roots as in II §16. -/
noncomputable section
open Perfection
namespace Absolute.Verified.Tate
variable (p : ℕ) [hp : Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
local notation "C" => coeffMonoidHom O p

omit [Fact p.Prime] in
theorem roots_eq_of_zero {x y : Perfection O p} (hx : C 0 x = 0) (hy : C 0 y = 0) : x = y := by
  apply Perfection.extMonoid
  intro n
  exact (eq_zero_of_pow_eq_zero ((coeffMonoidHom_pow_p_pow_self x n).trans hx)).trans
    (eq_zero_of_pow_eq_zero ((coeffMonoidHom_pow_p_pow_self y n).trans hy)).symm

variable [ValuationRing O]
omit [Fact p.Prime] in
theorem divides_of_power {x y : O} {n : ℕ} (hn : n ≠ 0) (h : x^n ∣ y^n) : x ∣ y := by
  rcases ValuationRing.dvd_total x y with hxy|⟨b,hb⟩
  · exact hxy
  by_cases hy : y = 0
  · rw [hy]; exact dvd_zero _
  obtain ⟨v,hv⟩ := h
  rw [hb,mul_pow,mul_assoc] at hv
  have h1 := mul_left_cancel₀ (pow_ne_zero n hy) ((mul_one (y^n)).trans hv)
  have hu := isUnit_iff_dvd_one.mpr ((dvd_pow_self b hn).trans (show b^n ∣ 1 from ⟨v,h1⟩))
  exact ⟨↑hu.unit⁻¹, by rw [hb, mul_assoc, hu.mul_val_inv, mul_one]⟩

theorem divides_roots {x y : Perfection O p} (h : C 0 x ∣ C 0 y) : x ∣ y := by
  by_cases hx : C 0 x = 0
  · rw [hx, zero_dvd_iff] at h
    rw [roots_eq_of_zero p hx h]
  have hn (n : ℕ) : C n x ≠ 0 := by
    intro hz
    apply hx
    rw [← coeffMonoidHom_pow_p_pow_self x n, hz, zero_pow (pow_ne_zero n hp.out.ne_zero)]
  have hd (n : ℕ) : C n x ∣ C n y := by
    apply divides_of_power (pow_ne_zero n hp.out.ne_zero)
    rwa [coeffMonoidHom_pow_p_pow_self,coeffMonoidHom_pow_p_pow_self]
  choose z hz using hd
  have compat (n : ℕ) : z (n+1)^p = z n := by
    apply mul_left_cancel₀ (hn n)
    rw [← hz n, ← coeffMonoidHom_pow_p' x n, ← mul_pow, ← hz, coeffMonoidHom_pow_p']
  exact ⟨⟨z,compat⟩,Perfection.extMonoid fun n => hz n⟩

variable [Fact (¬ IsUnit (p : O))] [IsAdicComplete (Ideal.span {(p : O)}) O]
local notation "E" => quotientMulEquiv p (Ideal.span {(p : O)})
local notation "T" => PreTilt O p

omit [ValuationRing O] in
theorem tilt_domain : IsDomain T := by
  have hzero : C 0 ((E).symm 0) = 0 := by
    rw [coeff_zero_symm_quotientMulEquiv, map_zero]
  have hz (x : T) (h : C 0 ((E).symm x) = 0) : x = 0 :=
    (E).symm.injective (roots_eq_of_zero p h hzero)
  have : Nontrivial T := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have : NoZeroDivisors T := by
    constructor
    intro x y h
    have he : C 0 ((E).symm (x*y)) = 0 := by rw [h]; exact hzero
    erw [map_mul (E).symm, map_mul] at he
    exact (mul_eq_zero.mp he).imp (hz x) (hz y)
  exact NoZeroDivisors.to_isDomain _

theorem tilt_valuation : letI := tilt_domain (O := O) p; ValuationRing T := by
  have := tilt_domain (O := O) p
  apply ValuationRing.iff_dvd_total.mpr
  constructor
  intro x y
  let e : Perfection O p ≃* T := E
  rcases ValuationRing.dvd_total (C 0 (e.symm x)) (C 0 (e.symm y)) with h|h
  · exact Or.inl ((map_dvd_iff e.symm).mp (divides_roots p h))
  · exact Or.inr ((map_dvd_iff e.symm).mp (divides_roots p h))

/-- The sequence begins with ζₚ, so this is ε^(1/p) in §16. -/
def rootParameter (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n) : T := E ⟨z,hz⟩

omit [IsDomain O] [ValuationRing O] in
theorem root_evaluation (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n) :
    WittVector.fontaineTheta O p (WittVector.teichmuller p (rootParameter p z hz)) = z 0 := by
  rw [WittVector.fontaineTheta_teichmuller]
  change teichmuller₀ p (Ideal.span {(p : O)}) (E ⟨z,hz⟩) = z 0
  rw [← coeff_zero_symm_quotientMulEquiv]
  exact congrArg (C 0) ((E).symm_apply_apply (⟨z,hz⟩ : Perfection O p))

end Absolute.Verified.Tate
