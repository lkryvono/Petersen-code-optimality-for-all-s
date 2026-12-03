import RieszProof.SlabExclusion
import RieszProof.CellCertSlabRects





noncomputable section
namespace Riesz10S3.Slabs
open ScalarBivar CellCert.SlabRects

theorem eval_slab_base (y x : ℝ) : eval base y x = Moments.L x * eval (Rlo 36) y x := by
  simp only [base, contactSquare, eval_mul, eval_pow, eval_sub, eval_X, eval_C, Moments.L]
  norm_num <;> ring <;> simp

theorem eval_slab_dx (y x : ℝ) : eval dx y x = denominator x := by
  norm_num [dx, eval_mul, eval_sub, eval_X, eval_C, eval_scale, denominator]

theorem eval_slab_dot (y x : ℝ) : eval CellCert.SlabRects.dot y x = innerDot x := by
  norm_num [CellCert.SlabRects.dot,eval_scale,eval_sub,eval_X,eval_C,innerDot]; ring

private theorem negative_price {y x p : ℝ} (hf : RegionFacts y x) (hp : 0 ≤ p)
    (hcert : 0 < Moments.L x * eval (Rlo 36) y x + eval hminus y x * denominator x * p) :
    -p < normalized y x := by
  apply (mul_lt_mul_iff_right₀ (mul_pos hf.denom_pos hf.hp_pos)).mp
  have h := mul_nonneg (sub_nonneg.mpr hf.min_le) (mul_nonneg hf.denom_pos.le hp)
  nlinarith only [hf.weighted,hcert,h]

private theorem positive_price {y x p : ℝ} (hf : RegionFacts y x) (hp : 0 ≤ p)
    (hcert : 0 < Moments.L x * eval (Rlo 36) y x -
      (eval hminus y x + 126*ScalarMiddle.eps) * denominator x * p) :
    p < normalized y x := by
  apply (mul_lt_mul_iff_right₀ (mul_pos hf.denom_pos hf.hp_pos)).mp
  have h := mul_nonneg (sub_nonneg.mpr hf.le_max) (mul_nonneg hf.denom_pos.le hp)
  nlinarith only [hf.weighted,hcert,h]

theorem s0_scalar {y x : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x ≤ 4.71)
    (h : 0 < eval s0 y x) :
    -0.00152 * (innerDot x)^2 < normalized y x := by
  simp only [ s0, eval_add,eval_mul,eval_scale,eval_pow,eval_slab_base,eval_slab_dx,eval_slab_dot] at h
  norm_num at h
  have hpos : 0 ≤ 0.00152*(innerDot x)^2 := by positivity
  have hc := negative_price (regionFacts hy hy' hx hx') hpos (by linarith only [h])
  linarith only [hc]

theorem s2_small_debit {y x : ℝ} (hy : 0.14 ≤ y) (hy' : y ≤ 0.30) (hx : 0.30 ≤ x) (hx' : x ≤ 4.71)
    (h : 0 < eval s2AllSmall y x) :
    -0.004*y*(innerDot x)^2 < normalized y x := by
  simp only [s2AllSmall,eval_add,eval_mul,eval_scale,eval_pow,eval_Y,
    eval_slab_base,eval_slab_dx,eval_slab_dot] at h
  norm_num at h
  have hy0 : 0 ≤ y := by linarith
  have hp : 0 ≤ 0.004*y*(innerDot x)^2 := by positivity
  have hc := negative_price (regionFacts (y:=y) (x:=x) (by linarith) (by linarith) (by linarith) hx') hp (by linarith only [h])
  linarith only [hc]

theorem s2_small_credit {y x : ℝ} (hy : 0.14 ≤ y) (hy' : y ≤ 0.30) (hx : 4.455 ≤ x) (hx' : x ≤ 4.71)
    (h : 0 < eval s2HighSmall y x) :
    0.033*y < normalized y x := by
  simp only [s2HighSmall,eval_sub,eval_mul,eval_add,eval_scale,eval_C,eval_Y,
    eval_slab_base,eval_slab_dx,hUpper] at h
  norm_num [ScalarMiddle.eps] at h
  have hy0 : 0 ≤ y := by linarith
  apply positive_price (regionFacts (y:=y) (x:=x) (by linarith) (by linarith) (by linarith) hx') (by positivity)
  unfold ScalarMiddle.eps
  nlinarith only [h]

theorem s2_large_credit {y x : ℝ} (hy : 0.30 ≤ y) (hy' : y ≤ 1.7) (hx : 4.455 ≤ x) (hx' : x ≤ 4.71)
    (h : 0 < eval s2HighLarge y x) :
    0.0122 < normalized y x := by
  simp only [s2HighLarge,eval_sub,eval_mul,eval_add,eval_scale,eval_C,
    eval_slab_base,eval_slab_dx,hUpper] at h
  norm_num [ScalarMiddle.eps] at h
  apply positive_price (regionFacts (y:=y) (x:=x) (by linarith) hy' (by linarith) hx') (by norm_num)
  unfold ScalarMiddle.eps
  nlinarith only [h]

end Riesz10S3.Slabs

