import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul

/- Scalar tame GL₂, Theorem A(1). See dossiers/scalar-tame.md.
   Restrict to z = d = 1 and y = 0. Write X for the coordinate x on that line.
   The open torus chart in the proof inverts X^2 - 1. The printed introductory
   quotient also inverts X. Here is the obstruction after clearing denominators. -/
namespace TorusRestriction

open Polynomial

/-- A polynomial times X never agrees with a determinant power on the open X-locus.
The second exponent allows for an extra localization factor in clearing denominators. -/
theorem no_inverse {k : Type*} [Field k] (f : k[X]) (a b : ℕ) :
    X ^ b * (X * f - (X ^ 2 - 1) ^ a) ≠ 0 := by
  intro h
  have hx : (X : k[X]) ^ b ≠ 0 := pow_ne_zero _ X_ne_zero
  have h' : X * f = (X ^ 2 - 1) ^ a :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)
  have he := congrArg (Polynomial.eval (0 : k)) h'
  simp only [eval_mul, eval_X, zero_mul, eval_pow, eval_sub, eval_one,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at he
  exact (pow_ne_zero a (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))) he.symm

/-- In contrast, a regular inverse exists on the support killed by u.
The matrix variable u is X₀² for the traceless part X₀ of Frobenius.
The scalar c represents the inverse determinant. -/
theorem on_kernel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x u c : R) (N : M) (h : (x^2 - u)*c = 1) (hu : u • N = 0) :
    x • ((x*c) • N) = N := by
  have hf : x * (x*c) = 1 + c*u := by linear_combination h
  rw [smul_smul, hf, add_smul, one_smul, mul_smul, hu, smul_zero, add_zero]

#print axioms no_inverse
#print axioms on_kernel

end TorusRestriction
