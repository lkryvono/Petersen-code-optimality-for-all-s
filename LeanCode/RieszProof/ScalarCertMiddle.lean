import RieszProof.ScalarCertMiddleData
import RieszProof.ScalarCertTaylor

namespace Riesz10S3.ScalarMiddle

private theorem affine_positive (f : ℝ → ℝ)
    (aff : ∀ w, f w = f 0 + (f 1 - f 0) * w)
    {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) (h₁ : 0 < f l) (h₂ : 0 < f r) : 0 < f x := by
  rw [aff x]
  rcases le_total 0 (f 1 - f 0) with h | h
  · exact (aff l ▸ h₁).trans_le (add_le_add (le_refl (f 0)) (mul_le_mul_of_nonneg_left hl h))
  · exact (aff r ▸ h₂).trans_le (add_le_add (le_refl (f 0)) (mul_le_mul_of_nonpos_left hr h))

/-- C5, including the common endpoint of the two branches of the seventh-power payment. -/
theorem coefficient_bounds {y : ℝ} (hl : 0.005 ≤ y) (hr : y ≤ 1.7) :
    let E := (2 : ℝ) ^ (1 + y)
    0 < hp y (polyExp y) - 63 * eps ∧ 0 < d y E ∧ 0 < hp y E ∧
      min 1 (7 * y / 5) / 300000 ≤ lam y E / hp y E := by
  let E := (2 : ℝ) ^ (1 + y)
  have err : |E - polyExp y| < eps := by
    convert ScalarCert.two_taylor_error (by linarith) hr using 1 <;> norm_num [eps, E, polyExp]
  have epos : 0 < eps := by norm_num [eps]
  have hl' : (7 : ℝ) / 1400 ≤ y := by linarith
  have hr' : y ≤ (2380 : ℝ) / 1400 := by linarith
  have ext (f : ℝ → ℝ) (aff : ∀ w, f w = f 0 + (f 1 - f 0) * w)
      (h₁ : 0 < f (polyExp y - eps)) (h₂ : 0 < f (polyExp y + eps)) :
      0 < f (polyExp y) ∧ 0 < f E := by
    obtain ⟨ha, hb⟩ := abs_lt.mp err
    exact ⟨affine_positive f aff (by linarith) (by linarith) h₁ h₂,
      affine_positive f aff (by linarith) (by linarith) h₁ h₂⟩
  have H := ext (hMargin y) (by intro w; unfold hMargin hp d lam U D; ring)
    (hMarginLower.positive hl' hr') (hMarginUpper.positive hl' hr')
  have C := ext (dMargin y) (by intro w; unfold dMargin d lam U D; ring)
    (dMarginLower.positive hl' hr') (dMarginUpper.positive hl' hr')
  have Hp : 0 < hp y E := by linarith only [show 0 < hp y E - 63 * eps from H.2, epos]
  refine ⟨H.1, C.2, Hp, (le_div_iff₀ Hp).mpr ?_⟩
  rcases le_total y (5 / 7) with hy | hy
  · have bound := ext (lowPay y) (by intro w; unfold lowPay hp d lam U D; ring)
      (lowPayLower.positive hl' (by linarith)) (lowPayUpper.positive hl' (by linarith))
    rw [min_eq_right (by linarith)]
    linarith only [show 0 < lam y E - (7 * y / 5) * hp y E / 300000 from bound.2]
  · have bound := ext (highPay y) (by intro w; unfold highPay hp d lam U D; ring)
      (highPayLower.positive (by linarith) hr') (highPayUpper.positive (by linarith) hr')
    rw [min_eq_left (by linarith)]
    linarith only [show 0 < lam y E - hp y E / 300000 from bound.2]

end Riesz10S3.ScalarMiddle
