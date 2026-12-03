import CAP.UniPos.Packed
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Riesz10S3.ScalarPackedRow
open CAP.UniPos Polynomial Finset

/-- A single packed integer comparison proves every coefficient comparison in the row. -/
theorem ge_coeff (w m : ℕ) (f g : Polynomial ℕ) (hw : 1 ≤ w)
    (hf : f.natDegree < m) (hg : g.natDegree < m)
    (hf1 : f.eval 1 < 2^(w-1)) (hg1 : g.eval 1 < 2^(w-1))
    (h : geTest w m (f.eval (2^w)) (g.eval (2^w)) = true) :
    ∀ i, g.coeff i ≤ f.coeff i := by
  rw [eval_two_pow w m f hf, eval_two_pow w m g hg] at h
  have inside := geTest_sound w m f.coeff g.coeff hw
    (fun i _ => (coeff_le_eval_one _ _).trans_lt hf1)
    (fun i _ => (coeff_le_eval_one _ _).trans_lt hg1) h
  intro i
  by_cases hi : i < m
  · exact inside i hi
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hg (le_of_not_gt hi))]
    exact Nat.zero_le _

/-- Soundness of a packed row at every nonnegative real homogeneous coordinate. -/
theorem ge_sound (w m : ℕ) (f g : Polynomial ℕ) (hw : 1 ≤ w)
    (hf : f.natDegree < m) (hg : g.natDegree < m)
    (hf1 : f.eval 1 < 2^(w-1)) (hg1 : g.eval 1 < 2^(w-1))
    (h : geTest w m (f.eval (2^w)) (g.eval (2^w)) = true) {z : ℝ} (hz : 0 ≤ z) :
    g.eval₂ (Nat.castRingHom ℝ) z ≤ f.eval₂ (Nat.castRingHom ℝ) z := by
  rw [eval₂_eq_sum_range' _ hg z, eval₂_eq_sum_range' _ hf z]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by change (g.coeff i : ℝ) ≤ (f.coeff i : ℝ); exact_mod_cast ge_coeff w m f g hw hf hg hf1 hg1 h i) (pow_nonneg hz i)

end Riesz10S3.ScalarPackedRow
