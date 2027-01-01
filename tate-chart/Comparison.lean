import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Fixed bounds and frames for the comparison of Volume I, §11. -/
noncomputable section
namespace Absolute.Manuscripts.I

/-- A fixed-bound comparison in frames. Keeping both companions is necessary
even when the leg equation specializes to zero, as in §11. -/
structure BoundedComparison {R Incoming Old : Type*} [CommRing R]
    [AddCommGroup Incoming] [Module R Incoming] [AddCommGroup Old] [Module R Old]
    (leg : R) (forwardBound reverseBound : ℕ) where
  forward : Incoming →ₗ[R] Old
  reverse : Old →ₗ[R] Incoming
  forward_reverse : forward.comp reverse = leg ^ (forwardBound + reverseBound) • LinearMap.id
  reverse_forward : reverse.comp forward = leg ^ (forwardBound + reverseBound) • LinearMap.id

end Absolute.Manuscripts.I

namespace ReturnTest

abbrev Frame (A : Type*) (n : ℕ) := Fin n → A

end ReturnTest

open Absolute.Manuscripts
namespace Absolute.Verified.Clearing
variable {R : Type*} [CommRing R]

abbrev Pair (d : R) (a b : ℕ) (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] := I.BoundedComparison (Incoming := M) (Old := N) d a b

end Absolute.Verified.Clearing
