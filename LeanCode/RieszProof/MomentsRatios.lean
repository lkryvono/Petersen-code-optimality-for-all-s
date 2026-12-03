import RieszProof.MomentsRatiosData

/-! The four continuous first-Hermite coefficient bounds and the collar estimate. -/
namespace Riesz10S3.Moments
open Ratio

private theorem actualA {y : ℝ} (hy : 0 < y) (hu : y ≤ 2.05) :
    0 < absA y ((2:ℝ)^(-(1+y))) := by
  have hm := absACheck.positive hy (by linarith)
  unfold absA Dr Ur at hm ⊢
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr (upperZ_bound hy.le hu))
    (show 0 ≤ 71.75+19.75*y by positivity)]
private theorem actualB {y : ℝ} (hy : 0 < y) (hu : y ≤ 2.05) :
    0 < absB y ((2:ℝ)^(-(1+y))) := by
  have hm := absBCheck.positive hy (by linarith)
  unfold absB Dr Vr at hm ⊢
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr (upperZ_bound hy.le hu))
    (show 0 ≤ 366+66*y by positivity)]
private theorem actualRA {y : ℝ} (hy : 0 < y) (hu : y ≤ 2.05) :
    0 < relA y ((2:ℝ)^(-(1+y))) ((5/8:ℝ)^y) := by
  have hm := relACheck.positive hy (by linarith)
  unfold relA Ur at hm ⊢
  have hn : 0 ≤ N y := by unfold N; positivity
  nlinarith only [hm,mul_nonneg hn (sub_nonneg.mpr (lowerY_bound hy.le hu)),
    mul_nonneg (show 0 ≤ 4+y by positivity) (sub_nonneg.mpr (upperZ_bound hy.le hu))]
private theorem actualRB {y : ℝ} (hy : 0 < y) (hu : y ≤ 2.05) :
    0 < relB y ((2:ℝ)^(-(1+y))) ((5/8:ℝ)^y) := by
  have hm := relBCheck.positive hy (by linarith)
  unfold relB Vr at hm ⊢
  have hn : 0 ≤ N y := by unfold N; positivity
  nlinarith only [hm,mul_nonneg hn (sub_nonneg.mpr (lowerY_bound hy.le hu)),
    mul_nonneg (show 0 ≤ 16*(1+y)+68 by positivity) (sub_nonneg.mpr (upperZ_bound hy.le hu))]
private theorem actualCollar {y : ℝ} (hy : 0 < y) (hu : y ≤ 0.005) :
    0 < collarA y ((2:ℝ)^(-(1+y))) := by
  have hm := collarACheck.positive hy (by linarith)
  unfold collarA Dr Ur at hm ⊢
  have hc : 0 ≤ 27*(4+y)-125*0.051*y*(5+y) := by
    nlinarith only [hy,hu,mul_nonneg (sub_nonneg.mpr hu) hy.le]
  nlinarith only [hm,mul_nonneg hc (sub_nonneg.mpr (upperZ_bound hy.le (by linarith)))]

private theorem undoD (p : ℝ) : (2:ℝ)^p * Dr (p-1) ((2:ℝ)^(-p)) = D p := by
  unfold Dr D
  rw [Real.rpow_neg (by norm_num)]
  field_simp
  ring
private theorem undoU (p : ℝ) : (2:ℝ)^p * Ur (p-1) ((2:ℝ)^(-p)) = U p := by
  unfold Ur U
  rw [Real.rpow_neg (by norm_num)]
  field_simp
  ring
private theorem undoV (p : ℝ) :
    (2:ℝ)^p * Vr (p-1) ((2:ℝ)^(-p)) = (26*p-68)*(2:ℝ)^p + 16*p + 68 := by
  unfold Vr
  rw [Real.rpow_neg (by norm_num)]
  field_simp
  ring
private theorem undoN (p : ℝ) : N (p-1) = (p-1)*p*(p+1)*(p+2) := by
  unfold N
  ring

theorem firstA_lt {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05) : firstA p < 0.058 := by
  have hm := actualA (y:=p-1) (by linarith) (by linarith)
  rw [show 1+(p-1)=p by ring] at hm
  have he := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p) hm
  unfold absA at he
  unfold firstA
  have hD := D_pos hp
  field_simp
  nlinarith only [he,undoD p,undoU p]

theorem firstB_lt {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05) : firstB p < 0.156 := by
  have hm := actualB (y:=p-1) (by linarith) (by linarith)
  rw [show 1+(p-1)=p by ring] at hm
  have he := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p) hm
  unfold absB at he
  unfold firstB
  have hD := D_pos hp
  field_simp
  nlinarith only [he,undoD p,undoV p]

theorem firstA_lt_firstL {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05) :
    firstA p < 0.329 * firstL p := by
  have hm := actualRA (y:=p-1) (by linarith) (by linarith)
  rw [show 1+(p-1)=p by ring] at hm
  have he := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p) hm
  unfold relA at he
  unfold firstA firstL
  have hD := D_pos hp
  field_simp
  rw [undoN] at he
  nlinarith only [he,undoU p]

theorem firstB_lt_firstL {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05) :
    firstB p < 1.175 * firstL p := by
  have hm := actualRB (y:=p-1) (by linarith) (by linarith)
  rw [show 1+(p-1)=p by ring] at hm
  have he := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p) hm
  unfold relB at he
  unfold firstB firstL
  have hD := D_pos hp
  field_simp
  rw [undoN] at he
  nlinarith only [he,undoV p]

theorem firstA_collar {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.005) :
    firstA p < 0.051*(p-1) := by
  have hm := actualCollar (y:=p-1) (by linarith) (by linarith)
  rw [show 1+(p-1)=p by ring] at hm
  have he := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p) hm
  unfold collarA at he
  unfold firstA
  have hD := D_pos hp
  field_simp
  nlinarith only [he,congrArg ((p-1)*·) (undoD p),undoU p]

#print axioms firstA_lt
#print axioms firstB_lt
#print axioms firstA_lt_firstL
#print axioms firstB_lt_firstL
#print axioms firstA_collar

end Riesz10S3.Moments