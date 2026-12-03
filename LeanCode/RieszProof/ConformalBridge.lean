import RieszProof.ConformalHarmonic
import RieszProof.ShellMarks

noncomputable section
namespace Riesz10S3
open Finset Moments

theorem abs_boostCross_le_of_cap {X : Cloud} (hX : IsConfiguration X) (e : Point)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57) :
    |boostCross e X| ≤ 9 * directionalVariance e X / (2*0.86) := by
  let z (i : Fin 10) := inner ℝ e (X i)
  have hsum : (∑ i, ∑ j ∈ Ioi i, ((z i)^2+(z j)^2)) = 9*directionalVariance e X := by
    have h := paired_endpoints (fun _ _ => 1) (fun i => (z i)^2) fun _ _ => rfl
    simp [← mul_sum] at h
    change _ = 9*∑ i, (z i)^2
    linarith
  have hw (i j : Fin 10) (hij : i < j) : dist (X i) (X j)^(-2:ℝ) ≤ 1/0.86 := by
    rw [Real.rpow_neg dist_nonneg, Real.rpow_two, dist_eq_norm, norm_sub_sq_real, hX.1 i, hX.1 j,
      ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hcap i j hij])
  have term (i j : Fin 10) (hij : i < j) :
      |dist (X i) (X j)^(-2:ℝ)*z i*z j| ≤ (1/(2*0.86))*((z i)^2+(z j)^2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    have h := mul_le_mul_of_nonneg_right (hw i j hij) (mul_nonneg (abs_nonneg (z i)) (abs_nonneg (z j)))
    nlinarith only [h, sq_nonneg (|z i|-|z j|), sq_abs (z i), sq_abs (z j)]
  calc
    _ ≤ ∑ i, |∑ j ∈ Ioi i, dist (X i) (X j)^(-2:ℝ)*z i*z j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j ∈ Ioi i, |dist (X i) (X j)^(-2:ℝ)*z i*z j| :=
      sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j ∈ Ioi i, (1/(2*0.86))*((z i)^2+(z j)^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j hj => term i j (mem_Ioi.mp hj)
    _ = _ := by simp only [← mul_sum, hsum]; ring

private theorem bridge_centroid_scalar {μ H J C : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 3.37)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (hdir : 0.36*(12.5+μ)*Real.sqrt C ≤ Real.sqrt (162*H) +
      0.36*Real.sqrt (2.75*(8*μ+1.26)*J)) : C ≤ 13*H + 0.6*J := by
  have cs := sqrtCauchy (show 0 ≤ (162:ℝ)/13 by norm_num)
    (show 0 ≤ 0.36^2*(5/3)*2.75*(8*μ+1.26) by positivity)
    (show 0 ≤ 13*H by positivity) (show 0 ≤ 0.6*J by positivity)
  have hroot : Real.sqrt (0.36^2*(5/3)*2.75*(8*μ+1.26)*(0.6*J)) =
      0.36*Real.sqrt (2.75*(8*μ+1.26)*J) := by
    rw [show 0.36^2*(5/3)*2.75*(8*μ+1.26)*(0.6*J) = 0.36^2*(2.75*(8*μ+1.26)*J) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.36)]
  rw [hroot, show 162/13*(13*H) = 162*H by ring] at cs
  have he := (pow_le_pow_left₀ (by positivity) hdir 2).trans cs
  simp only [mul_pow, Real.sq_sqrt hC] at he
  have hc : 162/13 + 0.36^2*(5/3)*2.75*(8*μ+1.26) ≤ 0.36^2*(12.5+μ)^2 := by
    nlinarith only [hμ, sq_nonneg (μ-3.37)]
  exact le_of_mul_le_mul_left (he.trans (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 13*H+0.6*J))) (by positivity)

/-- The conformal budget on the upper bridge, including the centroid-zero case. -/
theorem bridge_centroid_budget {X : Cloud} (hX : IsConfiguration X)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57)
    (hH : harmonicGap X ≤ 0.30) (hC : centroidSq X ≤ 1.26)
    (hmax : ∀ u : Point, ‖u‖ = 1 → directionalVariance u X ≤ 3.37) :
    centroidSq X ≤ 13*harmonicGap X + 0.6*harmonicJ X := by
  have hH₀ : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hJ₀ := harmonicJ_nonneg hX
  let m := ∑ i, X i
  by_cases hm : m = 0
  · have hz : centroidSq X = 0 := by change ‖m‖^2 = 0; rw [hm]; simp
    rw [hz]; positivity
  let e := ‖m‖⁻¹ • m
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn]
  have hcent : ∑ i, X i = √(centroidSq X) • e := by
    change m = √(‖m‖^2) • (‖m‖⁻¹ • m)
    rw [Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hC₀ : 0 ≤ centroidSq X := sq_nonneg _
  have hμ₀ : 0 ≤ directionalVariance e X := by unfold directionalVariance; positivity
  have hμ := hmax e he
  have hB : |boostCross e X| ≤ 18 := calc
    _ ≤ 9*directionalVariance e X/(2*0.86) := abs_boostCross_le_of_cap hX e hcap
    _ ≤ 9*3.37/(2*0.86) := by gcongr
    _ ≤ (18:ℝ) := by norm_num
  have hv2 := harmonic_boost_discriminant he hX (by linarith [(abs_le.mp hB).1])
    (by unfold harmonicGap at hH; linarith [(abs_le.mp hB).1])
  change _ ≤ 4*(45/2+boostCross e X)*harmonicGap X at hv2
  have hv : directionalForce 1 e X ≤ √(162*harmonicGap X) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hv2, mul_nonneg (sub_nonneg.mpr (abs_le.mp hB).2) hH₀]
  have h := directional_secant_bound he hcent hcap
  rw [Real.sq_sqrt hC₀] at h
  have hrem : |directionalSecantRemainder e X| ≤
      √(2.75*(8*directionalVariance e X+1.26)*harmonicJ X) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hC) hJ₀]
  exact bridge_centroid_scalar hμ₀ hμ hH₀ hJ₀ hC₀ (by
    linarith only [hv, directional_centroid_secant hX he hcent, hrem, neg_le_abs (directionalSecantRemainder e X)])

end Riesz10S3

