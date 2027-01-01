import Geometric

/-! Transport the given untilt evaluation along a ring map. The comparison
uses the map induced on the pretilt, with no naturality premise on θ. -/
noncomputable section
namespace Absolute.Verified.Tate
open WittVector
universe u v
variable (p : ℕ) [hp : Fact p.Prime]

theorem witt_ext {R B : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    [CommRing B] [IsHausdorff (Ideal.span {(p : B)}) B]
    (f g : WittVector p R →+* B)
    (h : ∀ x : R, f (teichmuller p x) = g (teichmuller p x)) : f = g := by
  apply RingHom.ext
  intro x
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : B)})]
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let c := WittVector.constantCoeff (p := p) (R := R)
    have hx : x - teichmuller p (c x) ∈ RingHom.ker c := by
      rw [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr (teichmuller_coeff_zero p _).symm
    unfold c at hx
    rw [ker_constantCoeff, Ideal.mem_span_singleton] at hx
    obtain ⟨y,hy⟩ := hx
    rw [sub_eq_iff_eq_add.mp hy, map_add, map_add, h, add_sub_add_right_eq_sub,
      map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (ih y)

variable {O : Type u} {P : Type v} [CommRing O] [CommRing P] (f : O →+* P)

def reduceModP : ModP O p →+* ModP P p :=
  Ideal.quotientMap _ f <| (Ideal.span_singleton_le_iff_mem _).mpr <|
    Ideal.mem_comap.mpr <| by rw [map_natCast]; exact Ideal.subset_span (Set.mem_singleton _)

variable [Fact (¬IsUnit (p : O))] [Fact (¬IsUnit (p : P))]
def tiltMap : PreTilt O p →+* PreTilt P p := Perfection.map p (reduceModP p f)

omit hp [Fact (¬IsUnit (p : O))] [Fact (¬IsUnit (p : P))] in
theorem roots_map (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n) :
    ∀ n, f (z (n+1))^p = f (z n) := fun n => by rw [← map_pow, hz]

variable [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : P)}) P]

theorem parameter_map (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n) :
    tiltMap p f (rootParameter p z hz) =
      rootParameter p (f ∘ z) (roots_map p f z hz) := by
  apply Perfection.ext
  intro n
  change reduceModP p f (Ideal.Quotient.mk _ (z n)) = Ideal.Quotient.mk _ (f (z n))
  exact Ideal.quotientMap_mk

theorem theta_natural :
    f.comp (fontaineTheta O p) = (fontaineTheta P p).comp (WittVector.map (tiltMap p f)) := by
  apply witt_ext p
  intro x
  obtain ⟨⟨z,hz⟩,rfl⟩ := (Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).surjective x
  change f (fontaineTheta O p (teichmuller p (rootParameter p z hz))) =
    fontaineTheta P p (WittVector.map (tiltMap p f) (teichmuller p (rootParameter p z hz)))
  rw [root_evaluation, map_teichmuller, parameter_map, root_evaluation]
  rfl


/-- The actual evaluation commutes with change of base even at a translated leg. -/
theorem shifted_natural (i : ℕ) :
    f.comp (shifted p (fontaineTheta O p) i) =
      (shifted p (fontaineTheta P p) i).comp (WittVector.map (tiltMap p f)) := by
  induction i with
  | zero => exact theta_natural p f
  | succ i ih =>
    apply RingHom.ext
    intro x
    let E := WittVector.frobeniusEquiv p (PreTilt O p)
    let D := WittVector.frobeniusEquiv p (PreTilt P p)
    let w := WittVector.map (p := p) (tiltMap p f)
    have he : w (E.symm x) = D.symm (w x) := by
      apply D.injective
      rw [RingEquiv.apply_symm_apply]
      exact (Absolute.Boundary.map_frob (tiltMap p f) (E.symm x)).symm.trans
        (congrArg w (E.apply_symm_apply x))
    change f.comp (shifted p (fontaineTheta O p) i) (E.symm x) =
      shifted p (fontaineTheta P p) i (D.symm (w x))
    rw [ih, ← he]
    rfl

variable [IsDomain O] [IsDomain P] [CharZero O] [CharZero P]
  [ValuationRing O] [ValuationRing P]

omit [Fact (¬IsUnit (p : O))] [Fact (¬IsUnit (p : P))]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : P)}) P]
  [ValuationRing O] [ValuationRing P] [CharZero O] in
theorem root_stays_primitive {x : O} (hx : IsPrimitiveRoot x p) : IsPrimitiveRoot (f x) p := by
  classical
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp.out
  · rw [Polynomial.mem_nthRootsFinset hp.out.pos, ← map_pow, hx.pow_eq_one, map_one]
  · intro he
    have h : Absolute.Boundary.bracket p x = 0 := hx.geom_sum_eq_zero hp.out.one_lt
    have hz := congrArg f h
    rw [Absolute.Boundary.map_bracket, he, Absolute.Boundary.bracket_one, map_zero] at hz
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hz

/-- Equality of extended ideals is stronger than mere vanishing on the source.
The hypothesis on z is removed on the geometric test by compatible_roots. -/
theorem kernel_change (z : ℕ → O) (hz : ∀ n, z (n+1)^p = z n)
    (hζ : IsPrimitiveRoot (z 0) p) (i : ℕ) :
    Ideal.map (WittVector.map (tiltMap p f)) (RingHom.ker (shifted p (fontaineTheta O p) i)) =
      RingHom.ker (shifted p (fontaineTheta P p) i) := by
  have hk := shifted_kernel p (fontaine_kernel p z hz hζ).2.2 i
  have hk' := shifted_kernel p (fontaine_kernel p (f ∘ z) (roots_map p f z hz)
    (root_stays_primitive p f hζ)).2.2 i
  rw [hk, hk', Ideal.map_span, Set.image_singleton]
  have h := word_natural p (tiltMap p f) (rootParameter p z hz) i 1
  simp only [word, Finset.range_one, Finset.prod_singleton, add_zero, parameter_map] at h
  rw [h]

end Absolute.Verified.Tate
