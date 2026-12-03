import RieszProof.MixedTangents
import RieszProof.ScalarCertBridge
import RieszProof.ScalarCertShell

noncomputable section
namespace Riesz10S3.PolePrices
open Moments MixedTangents

private def price (p x : ℝ) := K p x - lam p * B x

theorem bridge_bounds {p : ℝ} (hl : 61/20 ≤ p) (hu : p ≤ 15/4) :
    firstA p < 0.07 ∧ firstB p < 0.18 ∧ 0.45 < 102.5*price p 0 ∧
      0.01 < tangentSlope p 0-53*lam p ∧ 9 < h p ∧ 0 < d p ∧ d p < 0.65 := by
  obtain ⟨hA,hB,hK,hs,hh,hd,hd'⟩ := ScalarCover.Bridge.coefficient_bounds hl hu
  rw [slope_zero, price, at_zero]
  simp only [firstA, firstB, D, U, lam, B, h, d]
  exact ⟨hA,hB,by norm_num at *; linarith only [hK], hs, hh, by linarith only [hd],
    by linarith only [hd']⟩

private theorem price_eq_shell (p x : ℝ) : ScalarShell.price p x = price p x := by
  unfold ScalarShell.price price K f interp v L B ScalarShell.lam ScalarShell.D ScalarShell.U lam D U
  ring

private theorem slope_eq_shell (p : ℝ) : ScalarShell.Kprime p = tangentSlope p 0 := by
  rw [slope_zero, at_zero]
  rfl

private theorem pay {p x w : ℝ} (hx : x < 6) (hprice : 0.4*w/(41-6*x) ≤ price p x) :
    j x * w ≤ L x/(6-x)*(K p x-lam p*B x) := by
  have hden : 0 < 41-6*x := by linarith
  have hL : 0 ≤ L x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hprice (div_nonneg hL (sub_pos.mpr hx).le)
  unfold j
  refine le_trans (le_of_eq ?_) hh
  field_simp [hden.ne', (sub_pos.mpr hx).ne']
  ring

theorem bridge_price {p x : ℝ} (hl : 61/20 ≤ p) (hu : p ≤ 15/4) (hx : 0 ≤ x) (hx6 : x < 6) :
    j x * 0.45 ≤ L x/(6-x)*(K p x-lam p*B x) := by
  by_cases h1 : x=1
  · simp [h1, j, L]
  by_cases hr : x=7/2
  · simp [hr, j, L]
  obtain ⟨_,_,h0,hs,_,_,_⟩ := bridge_bounds hl hu
  have hi := price_increment (p := p) (y := 0) (x := x) (by linarith) le_rfl hx hx6
    (by norm_num) (by norm_num) h1 hr
  have hlin : 0.45/102.5+0.01*x ≤ price p x := by
    change _ ≤ price p x - price p 0 at hi
    nlinarith only [h0, hi, mul_le_mul_of_nonneg_right hs.le hx]
  apply pay hx6
  apply le_trans _ hlin
  apply (div_le_iff₀ (show 0 < 41-6*x by linarith)).mpr
  nlinarith only [hx, mul_nonneg hx (sub_nonneg.mpr hx6.le)]

private theorem propagate {p x y w : ℝ} (hp : 1 < p) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 2.5)
    (hw : w ≤ 0.70) (hy1 : y ≠ 1) (hyr : y ≠ 7/2) (hx1 : x ≠ 1) (hxr : x ≠ 7/2)
    (hsl : 0.0035 < tangentSlope p 0 - 53*lam p) (hval : 0.4*w/(41-6*y) < price p y) :
    0.4*w/(41-6*x) ≤ price p x := by
  have hincr := price_increment hp hy hyx (show x < 6 by linarith) hy1 hyr hx1 hxr
  change _ ≤ price p x - price p y at hincr
  have hDx : 26 ≤ 41-6*x := by linarith
  have hDy : 26 ≤ 41-6*y := by linarith
  have hproduct := mul_le_mul hDx hDy (by norm_num) (by linarith)
  have hcoef : 0.4*w*6 ≤ 0.0035*((41-6*x)*(41-6*y)) := by linarith only [hw,hproduct]
  calc
    _ ≤ 0.4*w/(41-6*y) + 0.0035*(x-y) := by
      apply (div_le_iff₀ (show 0 < 41-6*x by linarith)).mpr
      apply (mul_le_mul_iff_left₀ (show 0 < 41-6*y by linarith)).mp
      have he : (0.4*w/(41-6*y) + 0.0035*(x-y))*(41-6*x)*(41-6*y) =
          0.4*w*(41-6*x) + 0.0035*((41-6*x)*(41-6*y))*(x-y) := by
        field_simp [show 41-6*y ≠ 0 by linarith]
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hyx)]
    _ ≤ _ := by linarith only [hval,hincr,mul_le_mul_of_nonneg_right hsl.le (sub_nonneg.mpr hyx)]

/-- Unraised pointwise weights at the six shell cuts, in the order used in A17. -/
theorem shell_price {p x : ℝ} (hl : 2.70 ≤ p) (hu : p ≤ 3.05) (hx : 0 ≤ x) (hx6 : x < 6) :
    j x * (if x<0.30 then -0.14 else if x<0.34 then 0.03 else if x<0.42 then 0.06
      else if x<0.66 then 0.12 else if x<1.05 then 0.33 else 0.70) ≤
      L x/(6-x)*(K p x-lam p*B x) := by
  by_cases h1 : x=1
  · simp [h1, j, L]
  by_cases hr : x=7/2
  · simp [hr, j, L]
  have hp : 1 < p := by linarith
  obtain ⟨hs,_,_,h0,h30,h34,h42,h66,h105,h25⟩ := ScalarShell.coefficient_bounds hl hu
  rw [slope_eq_shell] at hs
  change 0.0035 < tangentSlope p 0-53*lam p at hs
  simp only [price_eq_shell] at h0 h30 h34 h42 h66 h105 h25
  apply pay hx6
  by_cases hx25 : x ≤ 2.5
  · split_ifs with h30' h34' h42' h66' h105'
    · apply propagate hp (y:=0) (by norm_num) hx hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs
      simpa using h0
    · exact propagate hp (by norm_num) (by linarith) hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs h30
    · exact propagate hp (by norm_num) (by linarith) hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs h34
    · exact propagate hp (by norm_num) (by linarith) hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs h42
    · exact propagate hp (by norm_num) (by linarith) hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs h66
    · exact propagate hp (by norm_num) (by linarith) hx25 (by norm_num) (by norm_num) (by norm_num) h1 hr hs h105
  · simp only [if_neg (show ¬x < 0.30 by linarith), if_neg (show ¬x < 0.34 by linarith),
      if_neg (show ¬x < 0.42 by linarith), if_neg (show ¬x < 0.66 by linarith),
      if_neg (show ¬x < 1.05 by linarith)]
    have hincr := price_increment hp (y:=2.5) (by norm_num) (by linarith) hx6
      (by norm_num) (by norm_num) h1 hr
    change _ ≤ price p x - price p 2.5 at hincr
    have hmon : 0 ≤ (tangentSlope p 0-53*lam p)*(x-2.5) :=
      mul_nonneg (by linarith) (by linarith)
    calc
      _ ≤ 0.4*0.70/5 := by apply (div_le_iff₀ (by linarith : 0 < 41-6*x)).2; linarith
      _ ≤ price p x := by linarith only [h25,hincr,hmon]

end Riesz10S3.PolePrices
