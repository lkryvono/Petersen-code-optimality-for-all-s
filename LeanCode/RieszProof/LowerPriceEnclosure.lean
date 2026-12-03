import RieszProof.LowerBandTransfer
import RieszProof.ScalarCertRegionTransfer

/-! C7 price inequalities written in the same variables as the pair sum. -/
noncomputable section
namespace Riesz10S3.Middle
open Moments ScalarBivar

theorem lower_moment_from_test {y x : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) (hx : 0 ≤ x) (hu : x ≤ 4.71)
    (ht : 0 < eval lowerMoment y x) :
    -(0.0213*y)*(L x/(27*(6-x))) ≤ phi (1+y) x / h' (1+y) := by
  have h := lower_moment (regionFacts lo (by linarith) hx hu) (by linarith) hu ht
  change _ ≤ normalized y x
  convert h using 1
  rw [show 1-innerDot x=(6-x)/3 by unfold innerDot; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem lower_band_from_test {y x : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) (hx : 0 ≤ x) (hu : x ≤ 4.71)
    (ht : 0 < eval (band thetaLow) y x) :
    lowerTheta y * bandSummand x ≤ phi (1+y) x / h' (1+y) := by
  have eqtheta : eval thetaLow y x = lowerTheta y := by
    norm_num [thetaLow, lowerTheta, eval_sub,eval_scale,eval_Y,eval_pow]
    ring
  have h := band_transfer thetaLow (regionFacts lo (by linarith) hx hu) hx hu
    (eqtheta ▸ (lower_theta_bounds lo hi).1.le) ht
  rw [eqtheta] at h
  simpa only [bandSummand,ell, normalized, mul_assoc] using h

end Riesz10S3.Middle
