import RieszProof.ConformalCross
import RieszProof.ConformalHarmonic

noncomputable section
namespace Riesz10S3
open Finset Moments

private theorem harmonicJ_nonneg_of_cap {X : Cloud}
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57) : 0 ≤ harmonicJ X := by
  have h := (sum_nonneg fun q _ => sq_nonneg _).trans (secant_square_sum_bound hcap)
  linarith

private theorem boost_cross_interval {X : Cloud} (hX : IsConfiguration X)
    {e : Point} (he : ‖e‖ = 1)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57)
    (hC : centroidSq X ≤ 1.07) (hJ : harmonicJ X ≤ 1.28)
    (hmax : ∀ u : Point, ‖u‖ = 1 → directionalVariance u X ≤ 3.34) :
    -3.2 ≤ boostCross e X ∧ boostCross e X ≤ 2.4 := by
  have hμ₀ : 0 ≤ directionalVariance e X := by unfold directionalVariance; positivity
  have hμ := hmax e he
  have hfb := frameVector_sq_le (by norm_num : 0 ≤ (3.34:ℝ)) hmax (e := e)
  have hcs := abs_real_inner_le_norm e (∑ i, X i)
  rw [he, one_mul] at hcs
  have hp : (inner ℝ e (∑ i, X i))^2 ≤ centroidSq X := by
    simpa only [centroidSq, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hcs
  have hr : (crossResidual e X)^2 ≤ (4.44:ℝ)^2 := calc
    _ ≤ 2.75*harmonicJ X*(directionalVariance e X)^2/2 := crossResidual_bound e hcap
    _ ≤ 2.75*1.28*(3.34:ℝ)^2/2 := by gcongr
    _ ≤ _ := by norm_num
  rw [cross_secant hX e]
  constructor <;> nlinarith only [hr, hC, hμ, hfb, hp, sq_nonneg (inner ℝ e (∑ i, X i)),
    sq_nonneg ‖frameVector e X‖, sq_nonneg (crossResidual e X-4.44),
    sq_nonneg (crossResidual e X+4.44)]

/-- Directional inequality retained in the shell argument (Blueprint A5). -/
theorem centroid_directional_estimate {X : Cloud} (hX : IsConfiguration X)
    {e : Point} (he : ‖e‖ = 1) (hcent : ∑ i, X i = √(centroidSq X) • e)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57)
    (hH : harmonicGap X ≤ 26/157) (hC : centroidSq X ≤ 1.07) (hJ : harmonicJ X ≤ 1.28)
    (hmax : ∀ u : Point, ‖u‖ = 1 → directionalVariance u X ≤ 3.34) :
    0.36*(12.5 + directionalVariance e X)*√(centroidSq X) ≤
      √(99.6*harmonicGap X) + 0.36*|directionalSecantRemainder e X| := by
  have hB := boost_cross_interval hX he hcap hC hJ hmax
  have hH₀ : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hd := harmonic_boost_discriminant he hX (by linarith [hB.1])
    (by unfold harmonicGap at hH; linarith [hB.1])
  change (directionalForce 1 e X)^2 ≤ 4*(45/2 + boostCross e X)*harmonicGap X at hd
  have hv : directionalForce 1 e X ≤ √(99.6*harmonicGap X) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hB.2) hH₀]
  linarith only [hv, directional_centroid_secant hX he hcent, neg_le_abs (directionalSecantRemainder e X)]

/-- The complete centroid budget of Section 3, using just the preceding weak-competitor bounds. -/
theorem centroid_budget_of_weak_bounds {X : Cloud} (hX : IsConfiguration X)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57)
    (hH : harmonicGap X ≤ 26/157) (hC : centroidSq X ≤ 1.07) (hJ : harmonicJ X ≤ 1.28)
    (hmax : ∀ u : Point, ‖u‖ = 1 → directionalVariance u X ≤ 3.34) :
    centroidSq X ≤ 12*harmonicGap X + (5/12)*harmonicJ X := by
  have hH₀ : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hJ₀ := harmonicJ_nonneg_of_cap hcap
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
  have h := directional_secant_bound he hcent hcap
  rw [Real.sq_sqrt hC₀] at h
  have hrem : |directionalSecantRemainder e X| ≤
      √(2.75*(8*directionalVariance e X+1.07)*harmonicJ X) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hC) hJ₀]
  exact centroidBudget hμ₀ (hmax e he) hH₀ hJ₀ hC₀ (by
    linarith only [centroid_directional_estimate hX he hcent hcap hH hC hJ hmax, hrem])

end Riesz10S3

