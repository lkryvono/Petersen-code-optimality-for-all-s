import RieszProof.LowerMomentBudget
import RieszProof.ScalarRegions.FullBand

/-! The certified full-support energy budget and positivity targets from A13. -/
noncomputable section
namespace Riesz10S3.Middle
open Moments ScalarBivar

theorem full_band_price {y x : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) (hx : 0 ≤ x) (hu : x ≤ 4.71) :
    lowerTheta y*bandSummand x ≤ phi (1+y) x / h' (1+y) :=
  lower_band_from_test lo hi hx hu (Regions.FullBand.positive
    (by norm_num [Regions.FullBand.box]; linarith) (by norm_num [Regions.FullBand.box]; linarith)
    (by simpa [Regions.FullBand.box] using hx) (by norm_num [Regions.FullBand.box]; linarith))

theorem certified_lower_bounds {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) :
    harmonicGap X ≤ 639/377090 ∧ centroidSq X ≤ 0.65*harmonicJ X ∧
      Moments.bandTarget 0.216 X ≤ 0 ∧ (y ≤ 0.10 → Moments.bandTarget 0.14 X ≤ 0) :=
  lower_from_two_prices lo hi hX hn hmin
    (fun _ h₁ h₂ => full_moment_price lo hi h₁ h₂)
    (fun _ h₁ h₂ => full_band_price lo hi h₁ h₂)

#print axioms certified_lower_bounds
end Riesz10S3.Middle
