import CAP.Interval.ElemSound
import CAP.Interval.ExpSound
import Mathlib.Tactic

/-! Logarithm and Taylor bounds for the middle-band exponential enclosures. -/

namespace Riesz10S3.ScalarCert

theorem log_two_enclosure :
    0.693147180559 < Real.log 2 ∧ Real.log 2 < 0.693147180560 := by
  have lo := CAP.Interval.log_series_lower (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 16
  have hi := CAP.Interval.log_series_upper (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

theorem log_six_fifths_enclosure :
    0.182321556793 < Real.log (6 / 5 : ℝ) ∧ Real.log (6 / 5 : ℝ) < 0.182321556794 := by
  have lo := CAP.Interval.log_series_lower (t := (1 / 11 : ℝ)) (by norm_num) (by norm_num) 8
  have hi := CAP.Interval.log_series_upper (t := (1 / 11 : ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

/-- The odd Taylor truncation used in the homogeneous-series lower bound. -/
theorem five_sixths_lower {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1.7) :
    let t := 0.18232156 * y
    0 < (∑ i ∈ Finset.range 6, (-t) ^ i / (i.factorial : ℝ)) ∧
    (∑ i ∈ Finset.range 6, (-t) ^ i / (i.factorial : ℝ)) ≤ (5 / 6 : ℝ) ^ y := by
  let t := 0.18232156 * y
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := by dsimp [t]; linarith
  have tail := CAP.Interval.exp_tail ht (n := 7) (by norm_num; linarith)
  have hL : -(0.18232156 : ℝ) ≤ Real.log (5 / 6 : ℝ) := by
    have hn := Real.log_inv (6 / 5 : ℝ)
    norm_num at hn
    linarith only [hn, log_six_fifths_enclosure.2]
  have hpow : Real.exp (-t) ≤ (5 / 6 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    simpa [t] using mul_le_mul_of_nonneg_right hL hy
  change 0 < (∑ i ∈ Finset.range 6, (-t) ^ i / (i.factorial : ℝ)) ∧ _
  constructor
  · norm_num [Finset.sum_range_succ, Nat.factorial]
    nlinarith only [ht', mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - t by linarith),
      mul_nonneg (pow_nonneg ht 4) (show 0 ≤ 5 - t by linarith)]
  · apply le_trans _ hpow
    change (∑ i ∈ Finset.range 6, (-t) ^ i / (i.factorial : ℝ)) ≤ Real.exp (-t)
    have h := (abs_le.mp tail).1
    rw [Finset.sum_range_succ] at h
    norm_num [Nat.factorial] at h
    nlinarith only [h, mul_nonneg (pow_nonneg ht 6) (show 0 ≤ 7 - 2 * t by linarith)]

private theorem positive_exp_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1.2) :
    |Real.exp x - ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ)| ≤
      2 * (x ^ 16 / (Nat.factorial 16 : ℝ)) := by
  have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 16, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 16) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    norm_num; linarith)
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h
  linarith

/-- The stated uniform absolute error for the degree-fifteen polynomial for `2^(1+y)`. -/
theorem two_taylor_error {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1.7) :
    |(2 : ℝ) ^ (1 + y) - 2 * ∑ i ∈ Finset.range 16,
      (0.693147180559 * y) ^ i / (i.factorial : ℝ)| < 0.00000001 := by
  let x := (0.693147180559 : ℝ) * y
  let v := Real.log 2 * y
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hu : x ≤ 1.2 := by dsimp [x]; linarith
  have hd : 0 ≤ v - x := by
    simpa [v, x, sub_mul] using mul_nonneg (sub_nonneg.mpr log_two_enclosure.1.le) hy
  have hd' : v - x ≤ 0.0000000000017 := by
    dsimp [v, x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr log_two_enclosure.2.le) hy, hy']
  have hv : v ≤ 2 := by linarith
  have hL := CAP.Interval.abs_exp_neg_sub_le (a := 1 - v) (b := 1 - x) (by linarith) (by linarith)
  have e (t : ℝ) : Real.exp t = Real.exp 1 * Real.exp (-(1 - t)) := by rw [← Real.exp_add]; ring_nf
  have hdiff : |Real.exp v - Real.exp x| ≤ 9 * |v - x| := by
    rw [e v, e x, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show 1 - v - (1 - x) = -(v - x) by ring, abs_neg] at hL
    nlinarith only [mul_le_mul_of_nonneg_left hL (Real.exp_pos 1).le,
      mul_nonneg (show 0 ≤ 3 - Real.exp 1 by linarith only [Real.exp_one_lt_d9]) (abs_nonneg (v-x))]
  have rest := positive_exp_tail hx hu
  have power := pow_le_pow_left₀ hx hu 16
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num) y, ← mul_sub, abs_mul]
  change |(2 : ℝ)| * |Real.exp v - ∑ i ∈ Finset.range 16, x ^ i / (i.factorial : ℝ)| < _
  have tri := abs_sub_le (Real.exp v) (Real.exp x) (∑ i ∈ Finset.range 16, x ^ i / (i.factorial : ℝ))
  rw [abs_of_nonneg hd] at hdiff
  norm_num [Nat.factorial] at rest power ⊢
  linarith

end Riesz10S3.ScalarCert
