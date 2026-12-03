import RieszProof.MiddleLower
import RieszProof.MiddleStationary
import RieszProof.WeakCompetitor

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP Moments

theorem sep_of_weak {X : Cloud} (hw : WeakBounds X) : Separated X := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · linarith only [hw.cap i j h]
  · rw [real_inner_comm]
    linarith only [hw.cap j i h]

theorem frameError_eq_defect {X : Cloud} (hX : IsConfiguration X) : frameError X = frameDefect X := by
  have hf := unordered_frame hX.1
  simp only [pairSum, filter_lt_eq_Ioi] at hf
  linarith only [hf, sum_pair_inner_sq hX]

theorem weightSum_eq_harmonicJ {X : Cloud} (hs : Separated X) : weightSum X = harmonicJ X := by
  unfold weightSum harmonicJ edges
  rw [sum_sigma]
  simp only [pairSum, filter_lt_eq_Ioi]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have ht := hs i j (mem_Ioi.mp hj).ne
  let t := inner ℝ (X i) (X j)
  have h1 : 1-t ≠ 0 := by dsimp [t]; linarith only [ht]
  have h2 : 23-18*t ≠ 0 := by dsimp [t]; linarith only [ht]
  change collarWeight t = Moments.j (3*(1+t))
  unfold collarWeight Moments.j Moments.L qP
  rw [show 6 - 3*(1+t) = 3*(1-t) by ring, show 41 - 6*(3*(1+t)) = 23-18*t by ring]
  field_simp [h1,h2]
  ring

theorem energyE_gap (X : Cloud) : energyE X - 45 / 2 = harmonicGap X :=
  congrArg (· - 45/2) (energy_two_eq_harmonic X).symm

theorem stationarityM_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ stationarityM y := by
  have hd := secantDen_pos hy
  unfold stationarityM
  positivity

/-- The stationarity inequality with the actual centroid squared, in a unit centroid
direction (arbitrary if the centroid is zero). -/
theorem exists_stationary_direction {y : ℝ} (hy : 0 ≤ y) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    (hs : Separated X) :
    ∃ e : Point, ‖e‖ = 1 ∧ centroidSq X * (stationarityGamma y + directionalVariance e X)^2 ≤
      2.75 * (stationarityM y)^2 * (8*directionalVariance e X+centroidSq X) * harmonicJ X := by
  let m := ∑ i, X i
  by_cases hm : m = 0
  · let e : Point := EuclideanSpace.single 0 1
    refine ⟨e, by simp [e], ?_⟩
    have hz : centroidSq X = 0 := by change ‖m‖^2 = 0; rw [hm]; simp
    rw [hz,zero_mul,add_zero]
    have hμ : 0 ≤ directionalVariance e X := sum_nonneg fun _ _ => sq_nonneg _
    have hJ := harmonicJ_nonneg hX
    positivity
  let e := ‖m‖⁻¹ • m
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hn]
  have hcent : ∑ i, X i = ‖m‖ • e := by change m = ‖m‖ • (‖m‖⁻¹ • m); simp [smul_smul,hn]
  exact ⟨e,he,stationary_directional_bound hy hX hmin hs he hcent⟩

/-- The full harmonic collar A9. The hypotheses express only a genuine global minimizer and its exponent. -/
theorem collar_minimizer {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.005) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*p) X ≤ energy (2*p) Y) : Congruent X P := by
  by_contra hNP
  let y := p-1
  have hy : 0 < y := sub_pos.mpr hp
  have h005 : y ≤ 0.005 := by dsimp [y]; linarith only [hu]
  have hp' : 1+y = p := by dsimp [y]; ring
  have hw := hmin P harmonic_endpoint.1
  have hb := weak_competitor_budget_of_le305 hp (by linarith) hX hw hNP
  have hs := sep_of_weak hb
  obtain ⟨e,he,hstat⟩ := exists_stationary_direction hy.le hX (by simpa only [hp'] using hmin) hs
  have hM := collar_secant_constants hy.le h005
  have hμ := hb.variance e he
  have hj := harmonicJ_nonneg hX
  have hc : 0 ≤ centroidSq X := sq_nonneg _
  have hpos : 0 ≤ (8*directionalVariance e X+centroidSq X) * harmonicJ X :=
    mul_nonneg (by linarith only [hμ.1, hc]) hj
  have hs2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (stationarityM_nonneg hy.le) hM.2 2) hpos
  have hcent : centroidSq X ≤ harmonicJ X / 3 :=
    collar_stationary_centroid hj (le_trans (by norm_num) hμ.1.le) hμ.2.le hb.centroid.le hM.1
      (by nlinarith only [hstat, hs2])
  have coeff := lower_coefficients hy (h005.trans (by norm_num))
  rw [hp'] at coeff
  have hcost := (first_comparison hp hX).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (D_pos hp).le))
  change harmonicGap X - firstA p * frameDefect X - firstB p * centroidSq X + firstL p * harmonicJ X ≤ 0 at hcost
  apply hNP
  apply collar_classify hX hs (firstL_pos hp) (A := firstA p) (B := firstB p) (by linarith only [coeff.1, h005]) coeff.2.2
  · rw [energyE_gap, weightSum_eq_harmonicJ hs, frameError_eq_defect hX, centroidBudget_eq_norm hX.1]
    change harmonicGap X + firstL p * harmonicJ X ≤ firstA p * frameDefect X + firstB p * centroidSq X
    linarith only [hcost]
  · rw [energyE_gap, frameError_eq_defect hX, centroidBudget_eq_norm hX.1]
    change 0.313*centroidSq X+0.238*frameDefect X < harmonicGap X+1/6
    linarith only [harmonic_LP_unmarked hX]
  · rw [weightSum_eq_harmonicJ hs, centroidBudget_eq_norm hX.1]
    exact hcent

end Riesz10S3.Middle