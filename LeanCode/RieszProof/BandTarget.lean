import RieszProof.MomentsCloud

/-! The lower- and ordinary-cell target in Section 6, equation (C1). -/
noncomputable section
namespace Riesz10S3.Moments

def bandSummand (x : ℝ) : ℝ := (x^6/62500-0.0106)*(L x/81)

def bandTarget (θ : ℝ) (X : Cloud) : ℝ :=
  harmonicGap X + θ * (powerGap 7 X / 300000 +
    ∑ e ∈ edges, bandSummand (shiftedDot X e))

/-- A positive target at a larger parameter certifies all intervening
positive parameters when the harmonic lower bound is available. -/
theorem bandTarget_pos_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {X : Cloud}
    (hH : 0 ≤ harmonicGap X) (hb : 0 < bandTarget b X) : 0 < bandTarget a X := by
  unfold bandTarget at *
  by_cases h : 0 ≤ powerGap 7 X / 300000 + ∑ e ∈ edges, bandSummand (shiftedDot X e)
  · by_cases ht : 0 < powerGap 7 X / 300000 + ∑ e ∈ edges, bandSummand (shiftedDot X e)
    · exact add_pos_of_nonneg_of_pos hH (mul_pos ha ht)
    · have hz := le_antisymm (le_of_not_gt ht) h
      simpa only [hz, mul_zero, add_zero] using hb
  · linarith only [hb, mul_le_mul_of_nonpos_right hab (le_of_not_ge h)]

end Riesz10S3.Moments
