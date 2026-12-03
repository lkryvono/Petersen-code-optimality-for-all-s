import RieszProof.MiddleCollarTheorem

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP Moments

theorem division_weight_bound {X : Cloud} (hX : IsConfiguration X) (hs : Separated X) :
    0 ≤ divisionSum X ∧ (54 / 205) * divisionSum X ≤ harmonicJ X := by
  have hnon (i j : Fin 10) (hij : i < j) : 0 ≤ divisionWeight (inner ℝ (X i) (X j)) := by
    have hu := hs i j hij.ne
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  refine ⟨?_, ?_⟩
  · unfold divisionSum pairSum
    exact sum_nonneg fun i _ => sum_nonneg fun j hj => hnon i j (mem_filter.mp hj).2
  rw [← weightSum_eq_harmonicJ hs]
  unfold divisionSum weightSum
  rw [← pairSum_mul_left]
  refine pairSum_le fun i j hij => ?_
  let t := inner ℝ (X i) (X j)
  have ht := hs i j hij.ne
  have hl := neg_le_of_abs_le (abs_real_inner_le_norm (X i) (X j))
  rw [hX.1, hX.1, one_mul] at hl
  have hq : 0 ≤ qP t := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : 0 < 1 - t := by dsimp [t]; linarith only [ht]
  have he : 0 < 23-18*t := by dsimp [t]; linarith only [ht]
  have hlow : 0 ≤ 1+t := by dsimp [t]; linarith only [hl]
  change 54/205 * (qP t / (1-t)) ≤ 54*qP t / (5*(1-t)*(23-18*t))
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hd) he)).mpr
  field_simp [hd.ne']
  nlinarith only [mul_nonneg (mul_nonneg hlow hq) hd.le, mul_nonneg hlow hq]

/-- Full-support lower branch of A13 on an actual minimizer, conditional only on the
corresponding scalar transfer from C7. -/
theorem lower_noncore_budget {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.18) {X : Cloud}
    (hX : IsConfiguration X) (hmin : ∀ Y, IsConfiguration Y → energy (2*p) X ≤ energy (2*p) Y)
    (hNP : ¬ Congruent X P)
    (hband : harmonicGap X ≤ 0.0213 * (p-1) * divisionSum X) :
    harmonicGap X ≤ 639 / 377090 ∧ centroidSq X ≤ 0.65 * harmonicJ X := by
  let y := p-1
  have hy : 0 < y := sub_pos.mpr hp
  have hy' : y ≤ 0.18 := by dsimp [y]; linarith only [hu]
  have heq : 1+y = p := by dsimp [y]; ring
  have hw := hmin P harmonic_endpoint.1
  have weak := weak_competitor_budget_of_le305 hp (by linarith only [hu]) hX hw hNP
  have hs := sep_of_weak weak
  obtain ⟨e, he, hstat⟩ := exists_stationary_direction hy.le hX (by simpa only [heq] using hmin) hs
  have hM := lower_secant_constants hy.le hy'
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hJ := harmonicJ_nonneg hX
  have hμ : 0 ≤ directionalVariance e X := sum_nonneg fun _ _ => sq_nonneg _
  have hsM := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (stationarityM_nonneg hy.le) hM.2 2)
    (mul_nonneg (show 0 ≤ 8*directionalVariance e X+centroidSq X by linarith only [hμ,hC]) hJ)
  have hstat' : centroidSq X * (stationarityGamma y + directionalVariance e X)^2 ≤
      2.75 * 1.33^2 * (8*directionalVariance e X+centroidSq X) * harmonicJ X := by
    nlinarith only [hsM,hstat]
  have hcost := (first_comparison hp hX).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (D_pos hp).le))
  change harmonicGap X - firstA p * frameDefect X - firstB p * centroidSq X + firstL p * harmonicJ X ≤ 0 at hcost
  have hgram := cubic_budget_identity hX.1 hs
  rw [energyE_gap, frameError_eq_defect hX, centroidBudget_eq_norm hX.1] at hgram
  have hc := lower_coefficients hy hy'
  rw [heq] at hc
  have hd := division_weight_bound hX hs
  apply lower_margin_from_stationarity (H := harmonicGap X) hy.le hy' (sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1)
    (frameDefect_nonneg X) hC hJ hd.1 (cubicMoment_nonneg hX.1) weak.frame weak.centroid hμ hM.1
    _ hstat' hc.2.1 hc.1 hc.2.2 _ _ hd.2 hband hgram
  · linarith only [variance_frame_bound hX.1 he]
  · linarith only [hcost]
  · linarith only [harmonic_LP_unmarked hX]

end Riesz10S3.Middle