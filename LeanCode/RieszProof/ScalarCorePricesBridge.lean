import RieszProof.MiddleTransfer
import RieszProof.ScalarCertRegionTransfer

namespace Riesz10S3.ScalarBivar
noncomputable section

/-- A positivity witness on one physical rectangle. -/
def PositiveOn (p : Bi) (yl yh xl xh : ℝ) := ∀ {y x : ℝ}, yl ≤ y → y ≤ yh → xl ≤ x → x ≤ xh →
  0 < eval p y x

theorem p_L (t : ℝ) : Moments.L (3*(1+t))/81 = S3N10.qP t := by unfold Moments.L S3N10.qP; ring

theorem eval_internal (y t : ℝ) : eval internal y (3*(1+t)) = (4*t^2+2*t-1)^2/2000 := by
  norm_num [internal, eval_scale,eval_pow,eval_sub,eval_add,eval_C,eval_dotSq, dot,eval_X,innerDot]
  ring

theorem eval_cross (y t : ℝ) : eval cross y (3*(1+t)) = t^2/100 := by
  norm_num [cross,eval_scale,eval_dotSq, innerDot]
  ring

theorem core_prices_of_tests {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7)
    (p : PositiveOn pCore 0.005 1.7 0.66 4.71)
    (deep : PositiveOn (qCore (-0.00042) internal) 0.005 1.7 0.42 0.66)
    (shallow : PositiveOn (qCore 0.00033 internal) 0.005 1.7 3.6504 4.71)
    (qc : PositiveOn (qCore 0.000055 cross) 0.005 1.7 1.98 4.71) : Middle.CorePrices y := by
  have h0 : 0 ≤ y := by linarith
  constructor
  · intro t ht ht'
    have h := p_core_transfer (regionFacts hy hy' (by linarith) ht') (p hy hy' ht ht')
    rwa [p_L] at h
  · intro t ht ht'
    have hq : 0 ≤ eval internal y (3*(1+t)) := by rw [eval_internal]; positivity
    have h := (q_core_transfer (-0.00042) internal
      (regionFacts hy hy' (by linarith) (by linarith)) h0 hq (deep hy hy' ht ht')).le
    rw [eval_internal] at h
    norm_num at h ⊢
    exact h
  · intro t ht ht'
    have hq : 0 ≤ eval internal y (3*(1+t)) := by rw [eval_internal]; positivity
    have h := (q_core_transfer 0.00033 internal
      (regionFacts hy hy' (by linarith) ht') h0 hq (shallow hy hy' ht ht')).le
    rw [eval_internal] at h
    norm_num at h ⊢
    exact h
  · intro t ht ht'
    have hq : 0 ≤ eval cross y (3*(1+t)) := by rw [eval_cross]; positivity
    have h := (q_core_transfer 0.000055 cross
      (regionFacts hy hy' (by linarith) ht') h0 hq (qc hy hy' ht ht')).le
    rw [eval_cross] at h
    norm_num at h ⊢
    exact h

end
end Riesz10S3.ScalarBivar
