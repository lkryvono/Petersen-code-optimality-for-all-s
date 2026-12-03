import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact scalar bounds for the bridge and the unbounded Riesz tail. -/

namespace Riesz10S3.ScalarCert

private theorem fourth_power (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (15 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (15 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast x 15]
  norm_num

theorem two_rpow_fifteen_fourths_lt : (2 : ℝ) ^ (15 / 4 : ℝ) < 27 / 2 := by
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [fourth_power _ (by norm_num)]; norm_num)

theorem rpow_fifteen_fourths_gt : 251 / 500 < (5 / 6 : ℝ) ^ (15 / 4 : ℝ) := by
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) (by rw [fourth_power _ (by norm_num)]; norm_num)

/-- The strictly positive reserve in the starting slope comparison at (p=15/4). -/
theorem tail_residual_base :
    let p : ℝ := 15 / 4
    let a := (5 / 6 : ℝ) ^ p
    let V := (2 : ℝ) ^ p - (25 * a + 7 * p - 21) / 4
    let W := 2 * p / 5 * (2 : ℝ) ^ p - 5 * a + 5 - 6 * p / 5
    17 / 4000 < W - 403 / 200 * V := by
  linarith only [two_rpow_fifteen_fourths_lt, rpow_fifteen_fourths_gt]

/-- The seven-power residual slope at the second contact. -/
theorem tail_rho_seven :
    let r : ℝ := 7 / 2
    (7 * r ^ 6 - 12 * r + 5) / (r ^ 7 - 6 * r ^ 2 + 5 * r) = 21898 / 10885 ∧
      (21898 / 10885 : ℝ) < 403 / 200 := by
  norm_num

/-- The discrete base cases used in bounding the low coefficients of the minorant. -/
theorem tail_base_constants :
    (36 : ℝ) < (7 / 2 : ℝ) ^ 5 ∧
    (2 : ℝ) ^ 5 < (5 / 3 : ℝ) ^ 7 ∧
    (10 / 21 : ℝ) ^ 7 < 1 / 180 ∧
    (21 / 40 : ℝ) ^ 2 < (5 / 6 : ℝ) ^ 7 ∧
    (5 / 27 : ℝ) < 9 / 40 ∧ (155 / 162 : ℝ) < 1 := by
  norm_num

/-- Strict Cauchy and support margins used to continue the bridge to (p=15/4). -/
theorem bridge_rational_margins :
    (1 / 6 : ℝ) / 0.168 < 1 ∧ (1 / 6 : ℝ) / 0.133 < 1.26 ∧
    (0.75 : ℝ) < 0.87 ^ 2 ∧ (4.5 : ℝ) * 3.37 / 0.86 < 18 ∧
    2 * (12.5 + 3.37 : ℝ) < 2.75 * 8 / 0.6 ∧
    162 / (13 * 0.36 ^ 2 : ℝ) + 2.75 * (8 * 3.37 + 1.26) / 0.6 < (12.5 + 3.37) ^ 2 ∧
    (0.4 : ℝ) * 0.45 * 6 / 17 ^ 2 < 0.01 ∧ (0.4 : ℝ) * 0.45 / 5 < 4 * 0.01 ∧
    (13 : ℝ) * 0.65 < 9 ∧ (0.6 : ℝ) * 0.65 < 0.45 := by
  norm_num

/-- The weighted shell prices, mark lift, and weighted centroid margin of C13. -/
theorem shell_rational_margins :
    (0.4 : ℝ) * 0.7 * 6 / 26 ^ 2 < 0.0035 ∧
    (5 : ℝ) * 0.17 * 0.022 < 5 * 0.0045 ∧
    5 * 2 * (2 * 0.34 / 3 : ℝ) * (1 / 0.03 - 1 / 0.06) +
    10 * 2 * (2 * 0.42 / 3) * (1 / 0.06 - 1 / 0.12) +
    13 * 2 * (2 * 0.66 / 3) * (1 / 0.12 - 1 / 0.33) +
    18 * 2 * (2 * 1.05 / 3) * (1 / 0.33 - 1 / 0.7) < 186 ∧
    0.62 * 8 * 2.75 / (0.7 : ℝ) < 2 * (12.5 + 1.66) ∧
    0.62 * (186 + 2.75 / 0.7 * (8 * 1.66 + 1.07)) + 99.6 * 0.62 / (0.36 ^ 2 * 10 : ℝ) <
      (12.5 + 1.66) ^ 2 := by
  norm_num

end Riesz10S3.ScalarCert
