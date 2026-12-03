import RieszProof.ScalarRegionBounds
import RieszProof.ScalarRegionCoefficients

namespace Riesz10S3.ScalarBivar
noncomputable section

theorem ordinary_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) (hx : 0.42 ≤ x) (hx' : x ≤ 4.71) :
    0 < normalized y x + capRate y * (innerDot x)^2 := by
  have facts := regionFacts hy hu (by linarith : 0 ≤ x) hx'
  by_cases h : y ≤ 0.2
  · have s := ordinary_transfer lowNum lowDen facts (by rw [eval_lowNum]; linarith)
      (by rw [eval_lowDen]; linarith) (Bindings.ordinaryLow hy h hx hx')
    simpa only [capRate,if_pos h,eval_lowNum,eval_lowDen] using s
  · have s := ordinary_transfer (C 0.00065) (C 1) facts (by norm_num [eval_C]) (by norm_num [eval_C])
      (Bindings.ordinaryHigh (le_of_not_ge h) hu hx hx')
    rw [capRate, if_neg h]
    norm_num [eval_C] at s ⊢
    exact s

theorem marked_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) (hx : 4.455 ≤ x) (hx' : x ≤ 4.71) :
    7.964 * capRate y - 0.00045 < normalized y x + capRate y * (innerDot x)^2 := by
  have hx0 : 0 ≤ x := by linarith
  have facts := regionFacts hy hu hx0 hx'
  by_cases h : y ≤ 0.2
  · have s := marked_transfer lowNum lowDen facts hx0 hx'
      (by rw [eval_lowNum]; linarith) (by rw [eval_lowDen]; linarith) (Bindings.markedLow hy h hx hx')
    simpa only [capRate,if_pos h,eval_lowNum,eval_lowDen] using s
  · have s := marked_transfer (C 0.00065) (C 1) facts hx0 hx' (by norm_num [eval_C]) (by norm_num [eval_C])
      (Bindings.markedHigh (le_of_not_ge h) hu hx hx')
    rw [capRate, if_neg h]
    norm_num [eval_C] at s ⊢
    exact s

theorem lower_moment_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 0.18) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    -(0.0213*y)*(Moments.L x/81)/(1-innerDot x) ≤ normalized y x :=
  lower_moment (regionFacts hy (by linarith) hx hx') (by linarith) hx' (Bindings.moment hy hu hx hx')

theorem lower_band_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 0.18) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    theta y * ell x * (Moments.L x/81) ≤ normalized y x := by
  have s := band_transfer thetaLow (regionFacts hy (by linarith) hx hx') hx hx'
    (by rw [eval_thetaLow]; exact (theta_bounds hy (by linarith)).1.le) (Bindings.full hy hu hx hx')
  simpa only [eval_thetaLow] using s

theorem narrow_band_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) (hx : 0.42 ≤ x) (hx' : x ≤ 4.455) :
    narrowTheta y * ell x * (Moments.L x/81) ≤ normalized y x := by
  have hxl : 0 ≤ x := by linarith
  have hxu : x ≤ 4.71 := by linarith
  have f := regionFacts hy hu hxl hxu
  by_cases h : y ≤ 0.8
  · have s := band_transfer thetaLow f hxl hxu (by rw [eval_thetaLow]; exact (theta_bounds hy h).1.le)
      (Bindings.narrowLo hy h hx hx')
    simpa only [narrowTheta,if_pos h,eval_thetaLow] using s
  · have s := band_transfer (C 0.88) f hxl hxu (by norm_num [eval_C])
      (Bindings.narrowHi (le_of_not_ge h) hu hx hx')
    rw [narrowTheta,if_neg h]
    norm_num [eval_C] at s ⊢
    exact s

theorem s2_band_price {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    min 1 (7*y/5) * ell x * (Moments.L x/81) ≤ normalized y x := by
  have f := regionFacts hy hu hx hx'
  by_cases h : y ≤ 5/7
  · have s := band_transfer thetaSlope f hx hx' (by rw [eval_thetaSlope]; linarith) (Bindings.s2Lo hy h hx hx')
    simpa only [min_eq_right (by linarith : 7*y/5 ≤ 1),eval_thetaSlope] using s
  · have s := band_transfer (C 1) f hx hx' (by norm_num [eval_C]) (Bindings.s2Hi (le_of_not_ge h) hu hx hx')
    norm_num [min_eq_left (by linarith : 1 ≤ 7*y/5),eval_C] at s ⊢
    exact s

end
end Riesz10S3.ScalarBivar
