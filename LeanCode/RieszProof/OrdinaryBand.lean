import RieszProof.MiddleTransfer
import RieszProof.ScalarRegionPrices

noncomputable section
namespace Riesz10S3.Middle
open S3N10 S3N10.CellP Moments

private theorem rate_nonneg {y : ℝ} (lo : 0.005 ≤ y) : 0 ≤ ScalarBivar.capRate y := by
  unfold ScalarBivar.capRate
  have h : 0 ≤ y := by linarith
  split_ifs <;> positivity

/-- In every ordinary nonslab cell, the cap is enforced by the actual C6
certificate for the two exponent subintervals. -/
theorem ordinary_dot_cap_of_margin {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hgap : 0.00045 < energyE X-45/2)
    (floor : ∀ i j, i ≠ j → -43/50 ≤ inner ℝ (X i) (X j)) :
    ∀ i j, i ≠ j → inner ℝ (X i) (X j) < 0.485 := by
  have td (t : ℝ) : ScalarBivar.innerDot (3*(1+t)) = t := by unfold ScalarBivar.innerDot; ring
  have cap := cap_from_prices_of_margin lo hi hc hn hw hgap floor (rate_nonneg lo)
    (fun t lt ut => by simpa only [middlePrice, ScalarBivar.normalized, td] using
      (ScalarBivar.ordinary_price lo hi lt ut).le)
    (fun t lt ut => by simpa only [middlePrice, ScalarBivar.normalized, td] using
      (ScalarBivar.marked_price lo hi lt ut).le)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact cap i j h
  · rw [real_inner_comm]; exact cap j i h

theorem ordinary_dot_cap {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hcell : InOrdinaryCell X)
    (floor : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j)) :
    ∀ i j, i ≠ j → inner ℝ (X i) (X j) < 0.485 := by
  have td (t : ℝ) : ScalarBivar.innerDot (3*(1+t)) = t := by unfold ScalarBivar.innerDot; ring
  have cap := cap_from_prices lo hi hc hn hw hcell floor (rate_nonneg lo)
    (fun t lt ut => by simpa only [middlePrice, ScalarBivar.normalized, td] using
      (ScalarBivar.ordinary_price lo hi lt ut).le)
    (fun t lt ut => by simpa only [middlePrice, ScalarBivar.normalized, td] using
      (ScalarBivar.marked_price lo hi lt ut).le)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact cap i j h
  · rw [real_inner_comm]; exact cap j i h

theorem narrowTheta_bounds {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7) :
    0 < ScalarBivar.narrowTheta y ∧ ScalarBivar.narrowTheta y ≤ theta y ∧
    ScalarBivar.narrowTheta y ≤ 0.88 := by
  unfold ScalarBivar.narrowTheta ScalarBivar.theta theta
  split_ifs with low
  · have mulbound := mul_nonneg (by linarith only [lo] : 0 ≤ y)
      (by linarith only [low] : 0 ≤ 0.8-y)
    have hsmall : 5*y/4-0.3*y^2 ≤ 0.88 := by
      nlinarith only [sq_nonneg (y-0.8),low]
    exact ⟨by nlinarith only [mulbound,lo],
      le_min (by linarith) (by nlinarith only [sq_nonneg y,lo]), hsmall⟩
  · exact ⟨by norm_num, le_min (by norm_num) (by linarith),le_rfl⟩

/-- Every non-Petersen weak competitor in an ordinary cell has a nonpositive
fixed target at 0.88 over the upper middle band. -/
theorem upper_target_budget {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hcell : InOrdinaryCell X)
    (floor : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j)) :
    Moments.bandTarget 0.88 X ≤ 0 := by
  have ly : 0.005 ≤ y := by linarith
  have cap := ordinary_dot_cap ly hi hc hn hw hcell floor
  obtain ⟨ha,hmax,h88⟩ := narrowTheta_bounds lo hi
  have hprice (_i _j : Fin 10) (ha' : _i < _j) :=
    ScalarBivar.narrow_band_price ly hi
      (by linarith only [floor _i _j ha'.ne] : 0.42 ≤ 3*(1+inner ℝ (X _i) (X _j)))
      (by linarith only [cap _i _j ha'.ne] : 3*(1+inner ℝ (X _i) (X _j)) ≤ 4.455)
  have hq (t : ℝ) : L (3*(1+t))/81 = qP t := by unfold L qP; ring
  have hnarrow := target_nonpositive ly hi hc hn hw hmax (fun i j hij => by
    simpa only [ScalarBivar.ell,ScalarBivar.normalized,middlePrice,hq,mul_assoc] using hprice i j hij)
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hc).1
  exact le_of_not_gt (fun h => hnarrow.not_gt (bandTarget_pos_of_le ha h88 hH h))

end Riesz10S3.Middle
