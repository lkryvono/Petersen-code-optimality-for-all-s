import RieszProof.BandTarget
import RieszProof.MiddleTransfer
import RieszProof.MiddleLowerTheorem

/-! Full-support C7 bounds on physical pair sums in A13. -/
noncomputable section
namespace Riesz10S3.Middle
open Moments S3N10 S3N10.CellP Finset

private theorem weight_in_x (t : ℝ) (ht : t < 1) :
    divisionWeight t = L (3*(1+t))/(27*(6-3*(1+t))) := by
  unfold divisionWeight qP L
  field_simp [show 1-t ≠ 0 by linarith, show 6-3*(1+t) ≠ 0 by linarith]
  ring

theorem full_support_box {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) {i j : Fin 10} (hij : i < j) :
    0 ≤ 3*(1+inner ℝ (X i) (X j)) ∧ 3*(1+inner ℝ (X i) (X j)) ≤ 4.71 := by
  have weak := weak_competitor_budget_of_le305 (by linarith : 1 < 1+y) (by linarith) hX hw hn
  have hl := neg_le_of_abs_le (abs_real_inner_le_norm (X i) (X j))
  rw [hX.1,hX.1,one_mul] at hl
  exact ⟨by linarith only [hl], by linarith only [weak.cap i j hij]⟩

/-- Summing the full-support lower-moment price over all actual pairs. -/
theorem full_moment_from_prices {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hscalar : ∀ x : ℝ, 0 ≤ x → x ≤ 4.71 →
      -(0.0213*y)*(L x/(27*(6-x))) ≤ phi (1+y) x / h' (1+y)) :
    harmonicGap X ≤ 0.0213*y*divisionSum X := by
  have hy : y ≤ 1.7 := by linarith
  have hterm (i j : Fin 10) (hij : i < j) :
      -(0.0213*y)*divisionWeight (inner ℝ (X i) (X j)) ≤ middlePrice y (inner ℝ (X i) (X j)) := by
    obtain ⟨hb,hu⟩ := full_support_box lo hy hX hn hw hij
    rw [weight_in_x _ (by linarith only [hu])]
    exact hscalar _ hb hu
  have hs := pairSum_le hterm
  rw [pairSum_mul_left] at hs
  have hweak := normalized_price_only lo hy hX hn hw
  rw [energyE_gap] at hweak
  unfold divisionSum
  linarith only [hs,hweak]

/-- Any nonnegative exponent weight below the seventh-power price yields
the C1 target inequality by summing its pointwise transfer. -/
theorem band_target_from_prices {y b : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hcoef : b ≤ theta y)
    (hscalar : ∀ i j : Fin 10, i < j → b*bandSummand (3*(1+inner ℝ (X i) (X j))) ≤
      middlePrice y (inner ℝ (X i) (X j))) : Moments.bandTarget b X ≤ 0 := by
  have hterm := pairSum_le hscalar
  rw [pairSum_mul_left] at hterm
  have hbase := normalized_weak lo hi hX hn hw
  have hξ := mul_le_mul_of_nonneg_right hcoef (powerGap_nonneg hX.1 7 (by decide))
  have htarget : (∑ e ∈ edges, bandSummand (Moments.shiftedDot X e)) =
      pairSum (fun i j => bandSummand (3*(1+inner ℝ (X i) (X j)))) := by
    simp [edges, sum_sigma, pairSum, filter_lt_eq_Ioi, Moments.shiftedDot]
  unfold Moments.bandTarget
  rw [htarget]
  nlinarith only [hterm,hbase,hξ]

def lowerTheta (y : ℝ) := 5*y/4-0.3*y^2

theorem lower_theta_bounds {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) :
    0 < lowerTheta y ∧ lowerTheta y ≤ theta y ∧ lowerTheta y ≤ 0.216 := by
  have h₁ := mul_nonneg (show 0 ≤ y by linarith) (sub_nonneg.mpr hi)
  have h₂ := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1.25-0.3*(0.18+y) by linarith)
  unfold lowerTheta theta
  exact ⟨by nlinarith only [lo,h₁], le_min (by nlinarith only [hi,sq_nonneg y])
    (by nlinarith only [lo,sq_nonneg y]), by nlinarith only [h₂]⟩

/-- Physical consequences of the two normalized C7 pointwise estimates.
The last two targets are exactly those tested by the fifteen fixed rows. -/
theorem lower_from_two_prices {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    (hmoment : ∀ x : ℝ, 0 ≤ x → x ≤ 4.71 →
      -(0.0213*y)*(L x/(27*(6-x))) ≤ phi (1+y) x / h' (1+y))
    (hband : ∀ x : ℝ, 0 ≤ x → x ≤ 4.71 →
      lowerTheta y * bandSummand x ≤ phi (1+y) x / h' (1+y)) :
    harmonicGap X ≤ 639/377090 ∧ centroidSq X ≤ 0.65*harmonicJ X ∧
      Moments.bandTarget 0.216 X ≤ 0 ∧ (y ≤ 0.10 → Moments.bandTarget 0.14 X ≤ 0) := by
  have hw := hmin P harmonic_endpoint.1
  have hy : y ≤ 1.7 := by linarith
  have hm := full_moment_from_prices lo hi hX hn hw hmoment
  have ht := lower_theta_bounds lo hi
  have hb := band_target_from_prices lo hy hX hn hw ht.2.1
    (fun i j hij => hband _ (full_support_box lo hy hX hn hw hij).1 (full_support_box lo hy hX hn hw hij).2)
  obtain ⟨hH,hC⟩ := lower_noncore_budget (p:=1+y) (by linarith) (by linarith) hX hmin hn
    (by simpa using hm)
  have hnon : 0 ≤ harmonicGap X := sub_nonneg.mpr ((harmonic_endpoint.2.2.2 X hX).1)
  have lift {a : ℝ} (ha : lowerTheta y ≤ a) : Moments.bandTarget a X ≤ 0 :=
    le_of_not_gt fun h => hb.not_gt (bandTarget_pos_of_le ht.1 ha hnon h)
  refine ⟨hH,hC,lift ht.2.2,fun h => lift ?_⟩
  unfold lowerTheta
  nlinarith only [h, sq_nonneg y]

end Riesz10S3.Middle
