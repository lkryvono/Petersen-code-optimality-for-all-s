import RieszProof.Moments
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Real first-Hermite coefficient bounds on the lower Riesz band. -/
namespace Riesz10S3.Middle
open Riesz10S3.Moments

private theorem two_power_lower {y : ℝ} (hy : 0 ≤ y) :
    1 + 0.6931 * y + (0.6931 * y) ^ 2 / 2 ≤ (2 : ℝ) ^ y := by
  have hz : 0 ≤ 0.6931 * y := mul_nonneg (by norm_num) hy
  have hlog : 0.6931 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he := Real.sum_le_exp_of_nonneg hz 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
  exact (by linarith only [he] : 1 + 0.6931 * y + (0.6931 * y) ^ 2 / 2 ≤ Real.exp (0.6931 * y)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hy))

private theorem firstL_formula (y : ℝ) :
    firstL (1 + y) = (5 / 4 : ℝ) ^ y * y * (1 + y) * (2 + y) * (3 + y) / (40 * D (1 + y)) := by
  unfold firstL
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, show 1 + y - 1 = y by ring]
  have hp := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5/8) (z := y)
  norm_num at hp
  rw [hp]
  ring

/-- Uniform real estimates on 0 < p−1 ≤ .18. These supply all three
coefficient comparisons in the lower-band Hermite budget and the collar. -/
theorem lower_coefficients {y : ℝ} (hy : 0 < y) (hy' : y ≤ 0.18) :
    firstA (1 + y) ≤ 0.05 * y ∧ 0.13 * y ≤ firstL (1 + y) ∧
      firstB (1 + y) ≤ 1.175 * firstL (1 + y) := by
  let z := (2 : ℝ) ^ y
  have hz : 1 + 0.6931 * y + (0.6931 * y) ^ 2 / 2 ≤ z := two_power_lower hy.le
  have hlin : 1 + 0.6931 * y ≤ z := by linarith only [hz, sq_nonneg (0.6931 * y)]
  have hD : 0 < D (1 + y) := D_pos (by linarith)
  have he : (2 : ℝ) ^ (1 + y) = 2 * z := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  have hd : D (1+y) = 5 + y + (-4 + 4*y) * z := by unfold D; rw [he]; ring
  have hu : U (1+y) = 4 + y + (-4 + 2*y) * z := by unfold U; rw [he]; ring
  have hN : 0 ≤ y * (1 + y) * (2 + y) * (3 + y) := by positivity
  have hpow : 1 ≤ (5/4:ℝ)^y := Real.one_le_rpow (by norm_num) hy.le
  have hLweak : y * (1+y)*(2+y)*(3+y) ≤ firstL (1+y) * (40 * D (1+y)) := by
    rw [firstL_formula, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) hN]
  have hDupper : D (1+y) ≤ 1 + 2.73*y := by
    nlinarith only [hd, mul_nonpos_of_nonpos_of_nonneg (show -4 + 4*y ≤ 0 by linarith) (sub_nonneg.mpr hlin),
      mul_nonneg (sub_nonneg.mpr hy') hy.le]
  have hy2 := sq_nonneg y
  have hy3 := pow_nonneg hy.le 3
  have hy4 := pow_nonneg hy.le 4
  have hy3u := mul_nonneg (sub_nonneg.mpr hy') hy2
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ (show 0 < 125 * D (1+y) by positivity)).mpr
    rw [hd, hu]
    have hc : 0 ≤ 108 - 79*y + 25*y^2 := by linarith only [hy', hy2]
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hz), hy.le, hy2, hy3u, hy4]
  · apply le_of_mul_le_mul_right _ (show 0 < 40 * D (1+y) by positivity)
    nlinarith only [hLweak, mul_le_mul_of_nonneg_right hDupper hy.le, hy.le, hy', hy2, hy3, hy4,
      mul_nonneg (sub_nonneg.mpr hy') hy.le]
  · apply (div_le_iff₀ (show 0 < 500 * D (1+y) by positivity)).mpr
    rw [he]
    have hc : 52*y-84 ≤ 0 := by linarith only [hy']
    nlinarith only [hLweak, mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hz), hy.le, hy2, hy3u, hy4]
end Riesz10S3.Middle