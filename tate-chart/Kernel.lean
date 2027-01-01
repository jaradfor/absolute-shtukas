import Primitive
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Recover the full kernel from the root witness in the manuscript.
First prove generation modulo p in the kernel, then lift in the complete
Witt ring. No finite generation hypothesis is used. -/
noncomputable section
open Absolute.Boundary WittVector
namespace Absolute.Verified.Tate

theorem principal_by_lifting {A : Type*} [CommRing A] (b : A)
    [IsAdicComplete (Ideal.span {b}) A] (K : Ideal A) (x : A) (hx : x ∈ K)
    (step : ∀ y ∈ K, ∃ a : A, ∃ z ∈ K, y - a * x = b * z) :
    K = Ideal.span {x} := by
  let I := Ideal.span {b}
  have : IsHausdorff I K := by
    refine ⟨fun y hy => Subtype.ext ?_⟩
    apply IsHausdorff.haus' (I := I) (M := A)
    intro n
    have hm := (hy n).map K.subtype
    rw [Submodule.map_smul'', map_zero] at hm
    exact hm.mono (smul_mono_right _ le_top)
  let f := LinearMap.toSpanSingleton A K (⟨x,hx⟩ : K)
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro w
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨a,z,hz,he⟩ := step y y.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    change y - f a ∈ I • (⊤ : Submodule A K)
    rw [show y - f a = b • (⟨z,hz⟩ : K) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  intro y hy
  obtain ⟨a,ha⟩ := hs ⟨y,hy⟩
  rw [Ideal.mem_span_singleton]
  exact ⟨a,(congrArg Subtype.val ha).symm.trans (mul_comm a x)⟩

variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  [IsDomain R] [PerfectRing R p] [ValuationRing R]
  {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
local notation "W" => WittVector p R
local notation "c" => WittVector.constantCoeff (p := p) (R := R)
local notation "red" => WittVector.map (p := p) (Ideal.Quotient.mk (Ring.jacobson R))

omit [IsDomain R] [ValuationRing R] in
theorem subtract_lift (θ : W →+* B) {x y : W} (hx : θ x = 0) (hy : θ y = 0)
    {b : R} (hb : c x = c y * b) :
    ∃ z : W, θ z = 0 ∧ x - teichmuller p b * y = (p : W) * z := by
  have h : x - teichmuller p b * y ∈ RingHom.ker c := by
    rw [RingHom.mem_ker, map_sub, map_mul, constantCoeff_apply (teichmuller p _),
      teichmuller_coeff_zero, hb, mul_comm, sub_self]
  rw [ker_constantCoeff, Ideal.mem_span_singleton] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z, ?_, hz⟩
  have h0 := congrArg θ hz
  rw [map_sub, hx, map_mul, hy, mul_zero, sub_zero, map_mul, map_natCast] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- In a valuation domain a kernel element reducing to p necessarily
has minimal leading coefficient under divisibility in the kernel. -/
theorem leading_divides (θ : W →+* B) {x y : W} (hx : θ x = 0)
    (hr : red x = p) (hy : θ y = 0) : c x ∣ c y := by
  rcases ValuationRing.dvd_total (c x) (c y) with h|⟨b,hb⟩
  · exact h
  by_cases hu : IsUnit b
  · exact ⟨↑hu.unit⁻¹, by rw [hb, mul_assoc, hu.mul_val_inv, mul_one]⟩
  have hj : b ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hu
  obtain ⟨z,hz,he⟩ := subtract_lift p θ hx hy hb
  have hu' : IsUnit z := by
    apply unit_of_reduction p
    rw [mul_comm, ← he, map_sub, hr, map_mul, map_teichmuller,
      Ideal.Quotient.eq_zero_iff_mem.mpr hj, teichmuller_zero, zero_mul, sub_zero]
  exact False.elim (not_isUnit_zero (M₀ := B) (hz ▸ hu'.map θ))

theorem kernel_from_root (θ : W →+* B) {t : R}
    (hroot : IsPrimitiveRoot (θ (teichmuller p t)) p) :
    t - 1 ≠ 0 ∧ ¬IsUnit (t - 1) ∧ RingHom.ker θ = Ideal.span {d p t} := by
  have ht : t - 1 ≠ 0 := by
    intro he
    apply hroot.ne_one hp.out.one_lt
    rw [sub_eq_zero.mp he, map_one, map_one]
  have hd : θ (d p t) = 0 := by
    rw [d, map_bracket]
    exact hroot.geom_sum_eq_zero hp.out.one_lt
  have hn : ¬IsUnit (t - 1) := by
    intro hu
    have hc : IsUnit (c (d p t)) := by rw [reduction p ht]; exact hu.pow _
    have h : IsUnit (d p t) := (WittVector.mkUnit (A := d p t) hc.unit_spec.symm).isUnit
    exact not_isUnit_zero (M₀ := B) (hd ▸ h.map θ)
  have hj : t - 1 ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hn
  refine ⟨ht, hn, principal_by_lifting (p : W) _ _ (RingHom.mem_ker.mpr hd) ?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := leading_divides p θ hd (factor_mod_radical p hj 0) (y := y)
    (RingHom.mem_ker.mp hy)
  obtain ⟨z,hz,he⟩ := subtract_lift p θ (RingHom.mem_ker.mp hy) hd hb
  exact ⟨teichmuller p b,z,RingHom.mem_ker.mpr hz,he⟩

end Absolute.Verified.Tate
