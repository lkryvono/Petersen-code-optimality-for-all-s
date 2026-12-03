import Subharmonic.OrdinaryPolynomial
import Mathlib.Tactic

namespace Subharmonic.Ordinary
open Finset

noncomputable def value (p : Poly) (z : ℝ) : ℝ :=
  ∑ j ∈ range p.length, (((p[j]?).getD 0 : ℚ) : ℝ) * z^j

@[simp] theorem value_nil (z : ℝ) : value [] z = 0 := rfl

@[simp] theorem value_cons (a : ℚ) (p : Poly) (z : ℝ) :
    value (a :: p) z = (a : ℝ) + value p z * z := by
  simp [value, sum_range_succ', pow_succ, sum_mul, mul_assoc, add_comm]

@[simp] theorem value_add (p q : Poly) (z : ℝ) :
    value (add p q) z = value p z + value q z := by
  induction p generalizing q <;> cases q <;> simp_all [add] <;> ring

@[simp] theorem value_scale (c : ℚ) (p : Poly) (z : ℝ) :
    value (scale c p) z = (c : ℝ) * value p z := by
  induction p <;> simp_all [scale] <;> ring

@[simp] theorem value_sub (p q : Poly) (z : ℝ) :
    value (sub p q) z = value p z - value q z := by simp [sub, sub_eq_add_neg]

@[simp] theorem value_linear (a b : ℚ) (p : Poly) (z : ℝ) :
    value (timesLinear a b p) z = ((a : ℝ) + (b : ℝ)*z)*value p z := by
  simp [timesLinear]; ring

theorem value_priced (r : List ℤ) (z : ℝ) :
    value (priced r) z = (price r 3 : ℝ) * (z^6 - (refMean 6 : ℝ)) +
      (price r 4 : ℝ) * ((2*z-1)+1/9) +
      (price r 5 : ℝ) * ((4*(2*z-1)^2-1)/3+1/9) +
      (price r 6 : ℝ) * (2*(2*z-1)^3-(2*z-1)+1/9) := by
  norm_num [priced, centeredPower, ultraspherical, chebyshevPair, timesLinear, sub,
    scale, add, List.replicate_succ]; ring

theorem value_residual (i : ℕ) (r : List ℤ) (z : ℝ) :
    value (residual i r) z = (1-z)*(value (objective i) z-value (priced r) z-(price r 19 : ℝ))
      - (price r 18 : ℝ) *(2*z-1)/4 := by
  norm_num [residual]; ring

end Subharmonic.Ordinary
