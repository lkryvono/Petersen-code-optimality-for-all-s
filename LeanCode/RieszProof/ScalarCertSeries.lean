import RieszProof.ScalarCertBivarSound
import RieszProof.Hermite

namespace Riesz10S3.ScalarSeries
open Finset
noncomputable section

/-- Coefficients of (1-u)^(-y), in a recurrence adapted to differentiation. -/
def binom : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, y => y / (k+1 : ℝ) * binom k (y+1)

def approx (n : ℕ) (y u : ℝ) := ∑ k ∈ range (n+1), binom k y * u^k
def rem (n : ℕ) (y u : ℝ) := (1-u)^(-y) - approx n y u

theorem binom_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ binom n y := by
  induction n generalizing y with
  | zero => simp [binom]
  | succ n ih => exact mul_nonneg (div_nonneg hy (by positivity)) (ih (by linarith))

theorem binom_succ (k : ℕ) (y : ℝ) : binom (k+1) y * (k+1 : ℝ) = y * binom k (y+1) := by
  simp only [binom]
  field_simp

theorem approx_deriv (n : ℕ) (y u : ℝ) :
    HasDerivAt (approx (n+1) y) (y * approx n (y+1) u) u := by
  have each (i : ℕ) : HasDerivAt (fun z : ℝ => binom (i+1) y * z^(i+1)) (y * binom i (y+1)*u^i) u := by
    convert! (hasDerivAt_pow (i+1) u).const_mul (binom (i+1) y) using 1
    push_cast
    rw [← mul_assoc, binom_succ]
  have sum := HasDerivAt.fun_sum (u := range (n+1)) (fun i _ => each i)
  convert! sum.add_const 1 using 1
  · funext z
    simp only [approx, sum_range_succ', binom, pow_zero, mul_one]
  · simp only [approx, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem rem_deriv (n : ℕ) (y u : ℝ) (hu : u < 1) :
    HasDerivAt (rem (n+1) y) (y * rem n (y+1) u) u := by
  have hf := ((hasDerivAt_id u).const_sub 1).rpow_const (p := -y) (Or.inl (by change 1-u ≠ 0; linarith))
  convert! hf.sub (approx_deriv n y u) using 1
  change y * ((1-u)^(-(y+1)) - approx n (y+1) u) = -1 * (-y) * (1-u)^(-y-1) - y*approx n (y+1) u
  rw [show -(y+1) = -y-1 by ring]
  ring

theorem rem_at_zero (n : ℕ) (y : ℝ) : rem n y 0 = 0 := by
  simp [rem, approx, sum_range_succ', binom]

/-- Positivity of every finite Taylor residual on the full physical interval. -/
theorem rem_nonneg (n : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hu' : u < 1) : 0 ≤ rem n y u := by
  induction n generalizing y u with
  | zero =>
    simp only [rem, approx, zero_add, sum_range_one, binom, pow_zero, mul_one, sub_nonneg]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  | succ n ih =>
    have hm : MonotoneOn (rem (n+1) y) (Set.Icc 0 u) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun z hz => (rem_deriv n y z (hz.2.trans_lt hu')).continuousAt.continuousWithinAt)
        (fun z hz => (rem_deriv n y z ((interior_subset hz).2.trans_lt hu')).hasDerivWithinAt)
        (fun z hz => mul_nonneg hy (ih (by linarith) (interior_subset hz).1 ((interior_subset hz).2.trans_lt hu')))
    simpa only [rem_at_zero] using hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu

end
end Riesz10S3.ScalarSeries
