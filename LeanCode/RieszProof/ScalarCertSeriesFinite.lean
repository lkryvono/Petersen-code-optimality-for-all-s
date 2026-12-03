import RieszProof.ScalarCertSeriesSum
namespace Riesz10S3.ScalarSeries
open Finset

noncomputable section
def normMono (k : ℕ) (x : ℝ) := errorOp ((2*x-7)/5)
  ((x/6)^k) ((1/6:ℝ)^k) ((7/12:ℝ)^k)
  ((5/12)*k*(1/6:ℝ)^(k-1)) ((5/12)*k*(7/12:ℝ)^(k-1))
def physMono (k : ℕ) (x : ℝ) := errorOp ((2*x-7)/5)
  (x^k) 1 ((7/2:ℝ)^k) ((5/2)*k) ((5/2)*k*(7/2:ℝ)^(k-1))

private theorem scaled_slope (k : ℕ) (s : ℝ) :
    6^k * ((5/12)*(k:ℝ)*(s/6)^(k-1)) = (5/2)*k*s^(k-1) := by
  cases k with
  | zero => norm_num
  | succ k =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,div_pow]
    field_simp
    ring

theorem mono_scale (k : ℕ) (x : ℝ) : (6:ℝ)^k * normMono k x = physMono k x := by
  have hval (s : ℝ) : (6:ℝ)^k * (s/6)^k = s^k := by
    rw [← mul_pow, show (6:ℝ)*(s/6) = s by ring]
  unfold normMono physMono
  rw [← op_scale, ← show (7/2:ℝ)/6=7/12 by norm_num, hval, hval, hval,
    scaled_slope k 1, scaled_slope k (7/2)]
  simp

theorem shape_sum (n : ℕ) (y x : ℝ) : shape n y ((2*x-7)/5) =
    ∑ k ∈ range (n+2), binom k y / 6^k * physMono k x := by
  have deriv (u : ℝ) : (5/12)*y*approx n (y+1) u =
      ∑ k ∈ range (n+2), binom k y * ((5/12)*k*u^(k-1)) := by
    rw [mul_assoc, ← sum_slopes, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  unfold shape
  rw [show arg ((2*x-7)/5) = x/6 by unfold arg; ring,deriv,deriv]
  simp only [approx]
  rw [op_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [op_scale]
  change binom k y * normMono k x = _
  rw [← mono_scale]
  field_simp

end
end Riesz10S3.ScalarSeries
