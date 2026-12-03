import RieszProof.CellCertSlabExtra
import RieszProof.CellCertSlabPrices
import RieszProof.ScalarCertRegionTransfer

namespace Riesz10S3.Slabs
noncomputable section
open ScalarBivar
open CellCert.Slabs
namespace S1

def q (y x : ℝ) : ℝ :=
  s1_a y * (3/(2*(6-x))-1/2) +
  s1_e y * ((x^7-(15+30*(7/2:ℝ)^7)/45)/6^7) -
  s1_c y * (2*(x/3-1)+2/9) + (1-s1_a y)*0.00466/45

private theorem quartics (y x : ℝ) :
    eval CellCert.SlabRects.s1a y x = s1_a y ∧
    eval CellCert.SlabRects.s1e y x = s1_e y ∧
    eval CellCert.SlabRects.s1c y x = s1_c y := by
  norm_num [CellCert.SlabRects.s1a, CellCert.SlabRects.s1e, CellCert.SlabRects.s1c,
    CellCert.SlabRects.quartic, eval_scale, eval_mul, eval_Y, eval_C, eval_add, s1_a, s1_e, s1_c]
  exact ⟨by ring, by ring, by ring⟩

theorem eval_Dq (y x : ℝ) (hx : x < 6) :
    eval CellCert.SlabRects.s1Dq y x = denominator x * q y x := by
  obtain ⟨ha,he,hc⟩ := quartics y x
  norm_num [CellCert.SlabRects.s1Dq, CellCert.SlabRects.dx, CellCert.SlabRects.c1,
    CellCert.SlabRects.dot, CellCert.SlabRects.w7, eval_add, eval_sub, eval_mul, eval_scale,
    eval_X, eval_C, eval_pow, ha, he, hc, denominator, q]
  field_simp [ne_of_gt (sub_pos.mpr hx)]
  ring

theorem q_lower {y x : ℝ} (yl : 0.005 ≤ y) (yh : y ≤ 1.7)
    (xl : 0.15 ≤ x) (xh : x ≤ 4.71) : -(0.24:ℝ) ≤ q y x := by
  have ha := s1_a_bounds y yl yh
  have he := s1_e_bounds y yl yh
  have hc := s1_c_bounds y yl yh
  have dh : (0:ℝ) ≤ 3/(2*(6-x)) := div_nonneg (by norm_num) (by linarith)
  have h7 := pow_le_pow_left₀ (show 0 ≤ x by linarith) (show x ≤ (6:ℝ) by linarith) 7
  have wh : (x^7-(15+30*(7/2:ℝ)^7)/45)/6^7 ≤ 1 := by
    rw [div_le_one (by norm_num : (0:ℝ)<6^7)]
    norm_num at h7 ⊢
    linarith
  have cmax : 2*(x/3-1)+2/9 ≤ 3 := by linarith
  have ah := mul_nonneg ha.1.le dh
  have ew := mul_nonneg_of_nonpos_of_nonpos he.2.le (sub_nonpos.mpr wh)
  have ct := mul_nonneg hc.1.le (sub_nonneg.mpr cmax)
  unfold q
  nlinarith only [ah, ew, ct, ha.2, he.1, hc.2]

private theorem eval_base (y x : ℝ) : eval CellCert.SlabRects.base y x =
    Moments.L x * eval (Rlo 36) y x := by
  unfold CellCert.SlabRects.base
  rw [eval_mul]
  apply congrArg (· * eval (Rlo 36) y x)
  norm_num [CellCert.SlabRects.contactSquare, eval_mul, eval_pow, eval_sub, eval_X, eval_C, Moments.L]
  ring

theorem scalar_of_rectangle {y x : ℝ} (yl : 0.005 ≤ y) (yh : y ≤ 1.7)
    (xl : 0.15 ≤ x) (xh : x ≤ 4.71) (test : 0 < eval CellCert.SlabRects.s1 y x) :
    0 < normalized y x + q y x := by
  have facts := regionFacts yl yh (by linarith : 0 ≤ x) xh
  have dmax : denominator x ≤ 246 := by
    unfold denominator
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 77-6*x by linarith)]
  have t0 := q_lower yl yh xl xh
  have dq : -100 ≤ denominator x * q y x := by
    nlinarith only [mul_nonneg facts.denom_pos.le (sub_nonneg.mpr t0), dmax]
  simp only [CellCert.SlabRects.s1, eval_sub, eval_add, eval_mul, eval_C, eval_base, eval_Dq y x (by linarith)] at test
  norm_num at test
  have adjust := mul_nonneg (sub_nonneg.mpr facts.min_le) (sub_nonneg.mpr dq)
  have maxerr := facts.le_max
  unfold ScalarMiddle.eps at maxerr
  apply (mul_pos_iff_of_pos_left (mul_pos facts.denom_pos facts.hp_pos)).mp
  nlinarith only [facts.weighted, test, adjust, maxerr]

end S1
end
end Riesz10S3.Slabs