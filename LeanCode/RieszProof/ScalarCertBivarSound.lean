import RieszProof.ScalarCertBivar
import RieszProof.Moments

namespace Riesz10S3.ScalarBivar
open MatchingCert

private theorem realizesQ : Realizes ratArithmetic (fun q : ℚ => (q : ℝ)) where
  rat _ := rfl
  add _ _ := Rat.cast_add _ _
  neg _ := Rat.cast_neg _
  mul _ _ := Rat.cast_mul _ _

theorem eval_expPoly (n : ℕ) (L : ℚ) (y x : ℝ) :
    eval (expPoly n L) y x = ∑ i ∈ Finset.range n, ((L : ℝ) * y) ^ i / (i.factorial : ℝ) := by
  unfold eval expPoly
  rw [horner_sum ratArithmetic.lift _ (realizesQ.lift x) y n _ (by simp)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < (List.range n).length := by simpa using hi
  simp [List.getElem?_map, List.getElem?_eq_getElem hi', horner, mul_pow, div_mul_eq_mul_div]

theorem eval_expTwo (y x : ℝ) : eval expTwo y x = ScalarMiddle.polyExp y := by
  simp only [expTwo, eval_scale, eval_expPoly, ScalarMiddle.polyExp]
  norm_num

theorem eval_hminus (y x : ℝ) :
    eval hminus y x = ScalarMiddle.hp y (ScalarMiddle.polyExp y) - 63 * ScalarMiddle.eps := by
  simp only [hminus, d, lam, U, D, eval_scale, eval_sub, eval_mul, eval_add, eval_Y, eval_C, eval_expTwo]
  norm_num [ScalarMiddle.hp, ScalarMiddle.d, ScalarMiddle.lam, ScalarMiddle.U, ScalarMiddle.D,
    ScalarMiddle.eps]
  ring

theorem eval_Rlo (n : ℕ) (y x : ℝ) :
    eval (Rlo n) y x =
      (41-6*x)*(eval (Klo n) y x - ScalarMiddle.lam y (ScalarMiddle.polyExp y)*ScalarMiddle.Bpoly x
      - 0.25*ScalarMiddle.eps) - ScalarMiddle.d y (ScalarMiddle.polyExp y)/6 - ScalarMiddle.eps/2 := by
  simp only [Rlo, B, d, lam, U, D, eval_scale, eval_sub, eval_mul, eval_add, eval_Y, eval_X, eval_pow,
    eval_C, eval_expTwo]
  norm_num [ScalarMiddle.d, ScalarMiddle.lam, ScalarMiddle.U, ScalarMiddle.D, ScalarMiddle.Bpoly,
    ScalarMiddle.eps]
  ring

/-- The weighted transfer also covers the contacts where the Lean quotient K is defined to be zero. -/
theorem weighted_transfer (n : ℕ) {y x : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1.7) (hx : 0 ≤ x)
    (hxu : x ≤ 4.71) (hK : x ≠ 1 → x ≠ 7/2 → eval (Klo n) y x ≤ Moments.K (1+y) x) :
    let E := (2 : ℝ)^(1+y)
    let R := (41-6*x)*(Moments.K (1+y) x-ScalarMiddle.lam y E*ScalarMiddle.Bpoly x) - ScalarMiddle.d y E/6
    (x-1)^2*(x-7/2)^2 * eval (Rlo n) y x ≤ (x-1)^2*(x-7/2)^2 * R := by
  by_cases h₁ : x=1
  · simp [h₁]
  by_cases h₂ : x=7/2
  · simp [h₂]
  rw [eval_Rlo]
  exact mul_le_mul_of_nonneg_left (ScalarMiddle.enclosure_transfer hy hu hx hxu (hK h₁ h₂)).1
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Riesz10S3.ScalarBivar
