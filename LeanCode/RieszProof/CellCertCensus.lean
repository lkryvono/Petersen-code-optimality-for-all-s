import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common fixed-target row of Blueprint C8. -/

namespace Riesz10S3.CellCert

noncomputable section

def denominator (t : ℝ) := (1 - t) * (23 - 18 * t)
def contactProduct (t : ℝ) := (t + 2 / 3) * (t - 1 / 6)
def seventhMean : ℝ := (15 + 30 * (7 / 2 : ℝ) ^ 7) / 45

noncomputable def censusPrice (t : ℝ) : ℝ :=
  let x := 3 * (1 + t)
  let g := contactProduct t
  let h := 1 / (2 * (1 - t)) - 1 / 2
  let c := 2 * t + 2 / 9
  let j := (54 / 5) * g ^ 2 / denominator t
  (1 - 0.98) * h +
    0.88 * ((x ^ 7 - seventhMean) / 300000 + (x ^ 6 / 62500 - 0.0106) * g ^ 2) -
    (4775 * c + 37504 * (12 * h + 5 * j / 12 - c) +
      10929 * (2 * t ^ 3 - t + 1 / 9) + 114578 * (x ^ 7 / seventhMean - 1)) / 10 ^ 7

noncomputable def censusNumerator (t : ℝ) : ℝ :=
  let x := 3 * (1 + t)
  let g := contactProduct t
  let d := denominator t
  let h := t * (23 - 18 * t) / 2
  let c := (2 * t + 2 / 9) * d
  (1 - 0.98) * h +
    0.88 * ((x ^ 7 - seventhMean) / 300000 + (x ^ 6 / 62500 - 0.0106) * g ^ 2) * d -
    (4775 * c + 37504 * (12 * h + 5 * ((54 / 5) * g ^ 2) / 12 - c) +
      10929 * (2 * t ^ 3 - t + 1 / 9) * d + 114578 * (x ^ 7 / seventhMean - 1) * d) / 10 ^ 7

theorem censusPrice_mul (t : ℝ) (ht : t < 1) :
    censusPrice t * denominator t = censusNumerator t := by
  have hd : 0 < denominator t := mul_pos (sub_pos.mpr ht) (by linarith)
  have hh : (1 / (2 * (1 - t)) - 1 / 2) * denominator t = t * (23 - 18*t) / 2 := by
    unfold denominator
    field_simp [ne_of_gt (sub_pos.mpr ht)] <;> ring
  have hj := div_mul_cancel₀ ((54 / 5 : ℝ) * contactProduct t ^ 2) hd.ne'
  unfold censusPrice censusNumerator
  linear_combination (1 - 0.98 - 37504 * 12 / 10^7) * hh - (37504 * 5 / 12 / 10^7) * hj

/-- A homogeneous polynomial with nonnegative integer coefficients. -/
def positiveForm (u v : ℝ) : List Nat → ℝ
  | [] => 0
  | a :: tail => a * v ^ tail.length + u * positiveForm u v tail

theorem positiveForm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (coeffs : List Nat) :
    0 ≤ positiveForm u v coeffs := by
  induction coeffs with
  | nil => exact le_refl 0
  | cons a tail ih => exact add_nonneg (mul_nonneg a.cast_nonneg (pow_nonneg hv _)) (mul_nonneg hu ih)

theorem bound_of_form {t a b price scale : ℝ} (left : a ≤ t) (right : t ≤ b)
    (upper : b < 1) (hs : 0 < scale) (coeffs : List Nat)
    (identity : positiveForm (t-a) (b-t) coeffs =
      scale * (censusNumerator t - price * denominator t)) : price ≤ censusPrice t := by
  have h := positiveForm_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right) coeffs
  rw [identity, ← censusPrice_mul t (right.trans_lt upper), ← sub_mul] at h
  have denpos : 0 < denominator t := mul_pos (sub_pos.mpr (right.trans_lt upper)) (by linarith)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right h hs) denpos)

end
end Riesz10S3.CellCert
