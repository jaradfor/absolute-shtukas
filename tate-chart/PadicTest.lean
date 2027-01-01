import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.AdicCompletion.Basic

/-! Realize the integral geometric test in mathlib's p-adic complex numbers.
Convert the metric on the field into the ideal-adic completeness required by θ. -/
noncomputable section
open Filter Topology
open scoped NNReal
namespace Absolute.Verified.Tate

theorem integers_adic {O K : Type*} [CommRing O] [NormedField K] [CompleteSpace K]
    [Algebra O K] {v : Valuation K ℝ≥0} (ho : v.Integers O)
    (hv : ∀ x : K, ‖x‖ = (v x : ℝ)) {a : O} (ha : ‖algebraMap O K a‖ < 1) :
    IsAdicComplete (Ideal.span {a}) O := by
  let f := algebraMap O K
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha
  have bound (n : ℕ) (x y : O) :
      x ≡ y [SMOD (Ideal.span {a})^n • (⊤ : Ideal O)] ↔ dist (f x) (f y) ≤ ‖f a‖^n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, ho.dvd_iff_le, ← NNReal.coe_le_coe, ← hv, ← hv,
        map_sub, map_pow, norm_pow, dist_eq_norm]
  rw [isAdicComplete_iff, isHausdorff_iff]
  constructor
  · intro x hx
    apply ho.hom_inj
    apply dist_le_zero.mp
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hpow fun n => (bound n x 0).mp (hx n)
  · refine ⟨fun x hx => ?_⟩
    have h : CauchySeq (fun n => f (x n)) :=
      cauchySeq_of_le_tendsto_0' _ (fun n m hnm => (bound n _ _).mp (hx hnm)) hpow
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete h
    have hy1 : ‖y‖ ≤ 1 := by
      apply le_of_tendsto hy.norm
      exact Eventually.of_forall fun n => (hv (f (x n))).le.trans
        (by exact_mod_cast ho.map_le_one (x n))
    rw [hv] at hy1
    obtain ⟨z,hz⟩ := ho.exists_of_le_one (r := y) (by exact_mod_cast hy1)
    refine ⟨z,fun n => (bound n _ _).mpr ?_⟩
    change dist _ (algebraMap O K z) ≤ _
    rw [hz]
    exact le_of_tendsto (tendsto_const_nhds.dist hy) <|
      (eventually_ge_atTop n).mono fun m hnm => (bound n _ _).mp (hx hnm)

variable (p : ℕ) [hp : Fact p.Prime]
open MonoidWithZeroHom.ValueGroup₀

theorem cp_norm (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) := by
  rw [PadicComplex.norm_eq_norm]
  simp only [Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  rw [Valuation.embedding_restrict (PadicComplex.valued p).v x]

theorem cp_small : Valued.v (p : ℂ_[p]) < 1 := by
  rw [PadicComplex.valuation_p, one_div]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem cp_nonunit : ¬IsUnit (p : 𝓞_ℂ_[p]) := by
  intro h
  have he := (PadicComplexInt.integers p).one_of_isUnit h
  rw [map_natCast] at he
  exact (cp_small p).ne he

theorem cp_complete : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := by
  apply integers_adic (PadicComplexInt.integers p) (cp_norm p)
  rw [map_natCast, cp_norm]
  exact_mod_cast cp_small p

end Absolute.Verified.Tate
