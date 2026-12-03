import RieszProof.ScalarCertSeriesJet
namespace Riesz10S3.ScalarSeries
open Finset
noncomputable section

theorem binom_shift (n : ℕ) (y : ℝ) : y * binom n (y+1) = binom n y * (y+n) := by
  induction n generalizing y with
  | zero => simp [binom]
  | succ n ih =>
    simp only [binom, Nat.cast_succ]
    have h := ih (y+1)
    field_simp
    linear_combination y * h

theorem weight_eq (k : ℕ) (y x : ℝ) : ScalarBivar.eval (ScalarBivar.weight k) y x =
    binom k y / 6^k := by
  induction k with
  | zero => simp [ScalarBivar.weight,ScalarBivar.eval_C,binom]
  | succ n ih =>
    simp only [ScalarBivar.weight, ScalarBivar.eval_scale,ScalarBivar.eval_add,ScalarBivar.eval_C,
      ScalarBivar.eval_mul, ScalarBivar.eval_Y,ih, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast,binom,pow_succ]
    have hi := binom_shift n y
    field_simp
    linarith

theorem sum_slopes (n : ℕ) (y u : ℝ) :
    ∑ k ∈ range (n+2), (binom k y * k) * u^(k-1) = y * approx n (y+1) u := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_succ, binom_succ, approx,
    Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem op_add (t f a b c d F A B C D : ℝ) :
    errorOp t (f+F) (a+A) (b+B) (c+C) (d+D) =
      errorOp t f a b c d + errorOp t F A B C D := by unfold errorOp; ring
theorem op_sub (t f a b c d F A B C D : ℝ) :
    errorOp t (f-F) (a-A) (b-B) (c-C) (d-D) =
      errorOp t f a b c d - errorOp t F A B C D := by unfold errorOp; ring
theorem op_scale (t k f a b c d : ℝ) :
    errorOp t (k*f) (k*a) (k*b) (k*c) (k*d) = k*errorOp t f a b c d := by unfold errorOp; ring
theorem op_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (t : ℝ) (f a b c d : ι → ℝ) :
    errorOp t (∑i ∈ s, f i) (∑i ∈ s, a i) (∑i ∈ s,b i) (∑i ∈ s,c i) (∑i ∈ s,d i) =
      ∑i ∈ s, errorOp t (f i) (a i) (b i) (c i) (d i) := by
  induction s using Finset.induction_on with
  | empty => simp [errorOp]
  | insert i s hin ih => simp only [sum_insert hin, op_add, ih]

def shape (n : ℕ) (y z : ℝ) :=
  errorOp z (approx (n+1) y (arg z)) (approx (n+1) y (1/6)) (approx (n+1) y (7/12))
    ((5/12)*y*approx n (y+1) (1/6)) ((5/12)*y*approx n (y+1) (7/12))
def full (y z : ℝ) :=
  errorOp z ((1-arg z)^(-y)) ((5/6:ℝ)^(-y)) ((5/12:ℝ)^(-y))
    ((5/12)*y*(5/6:ℝ)^(-(y+1))) ((5/12)*y*(5/12:ℝ)^(-(y+1)))

theorem full_ge_shape (n : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hz : -7/5 ≤ z) (hzu : z < 1) :
    shape (n+3) y z ≤ full y z := by
  have h := residual_error n hy hz hzu
  rw [error_eq_op] at h
  dsimp [residualJet,step,rem] at h
  norm_num [arg] at h
  unfold full shape errorOp arg at *
  rw [show -(y+1) = -1 + -y by ring]
  linarith only [h]

end
end Riesz10S3.ScalarSeries
