import RieszProof.ScalarCertRegionTransfer
namespace Riesz10S3.ScalarBivar
noncomputable section
def capRate (y : ℝ) := if y ≤ 0.2 then 0.0059*y/(1+4.5*y) else 0.00065
def theta (y : ℝ) := 5*y/4 - 0.3*y^2
def narrowTheta (y : ℝ) := if y ≤ 0.8 then theta y else 0.88

theorem eval_thetaLow (y x : ℝ) : eval thetaLow y x = theta y := by
  norm_num [thetaLow,theta,eval_sub,eval_scale,eval_Y,eval_pow]; ring
theorem eval_thetaSlope (y x : ℝ) : eval thetaSlope y x = 7*y/5 := by
  norm_num [thetaSlope,eval_scale,eval_Y]; ring
theorem eval_lowNum (y x : ℝ) : eval lowNum y x = 0.0059*y := by norm_num [lowNum,eval_scale,eval_Y]
theorem eval_lowDen (y x : ℝ) : eval lowDen y x = 1+4.5*y := by norm_num [lowDen,eval_scale,eval_Y,eval_C,eval_add]

theorem theta_bounds {y : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 0.8) : 0 < theta y ∧ theta y ≤ min 1 (7*y/5) := by
  unfold theta
  have hy0 : 0 < y := by linarith
  constructor
  · nlinarith only [mul_pos hy0 (show 0 < 5/4-0.3*y by linarith)]
  · exact le_min (by nlinarith only [hu,sq_nonneg y]) (by nlinarith only [hy0,sq_nonneg y])

end
end Riesz10S3.ScalarBivar
