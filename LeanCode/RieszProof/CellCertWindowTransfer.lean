import RieszProof.CellCertWindowRegistry
import RieszProof.ScalarCertRegionTransfer
import RieszProof.CellCertWindows

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section

def priceFactor (w : Window) (y : ℝ) : ℝ := if w.scaled then y / w.hi else 1

private theorem eval_factor (w : Window) (y x : ℝ) :
    eval (if w.scaled then scale (1/w.hi) Y else C 1) y x = priceFactor w y := by
  cases h : w.scaled <;> simp [h, priceFactor, eval_C, eval_scale, eval_Y, div_eq_mul_inv, mul_comm]

private theorem eval_total (c : Cell) (w : Window) (tau : ℕ) (upper : Bool) (y x : ℝ) :
    eval (total c w tau upper) y x =
    Moments.L x * eval (Rlo 40) y x +
      (priceFactor w y * eval (atom c w tau) y x) *
        (eval hminus y x + if upper then 126 * ScalarMiddle.eps else 0) := by
  have hcontact : eval contacts y x = Moments.L x := by
    norm_num [contacts, eval_pow, eval_mul, eval_sub, eval_C, eval_X, Moments.L]
    ring
  have hfactor : eval (if w.scaled then scale w.hi⁻¹ Y else C 1) y x = priceFactor w y := by
    simpa only [one_div] using eval_factor w y x
  cases upper <;> norm_num [total, base, correction, eval_add, eval_mul, eval_C, hcontact,
    hfactor, ScalarMiddle.eps] <;> ring

private theorem affine_positive {a b l h r : ℝ}
    (lo : 0 < a+b*l) (hi : 0 < a+b*r) (hl : l≤h) (hr : h≤r) : 0 < a+b*h := by
  rcases le_total 0 b with hb | hb
  · exact lo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hl hb) _)
  · exact hi.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hr hb) _)

/-- Transfer both strict endpoint signs through the actual h' and weighted
degree-40 remainder. This includes the two contact abscissas. -/
theorem physical_of_prices (c : Cell) (w : Window) (tau : ℕ) {y x : ℝ}
    (low : Price c w tau false) (high : Price c w tau true)
    (hyl : (w.lo : ℝ) ≤ y) (hyh : y ≤ (w.hi : ℝ))
    (hxl : ((3*(1+(edgeInterval c.cert tau).1) : ℚ) : ℝ) ≤ x)
    (hxh : x ≤ ((3*(1+min (edgeInterval c.cert tau).2 (97/200)) : ℚ) : ℝ))
    (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    0 < normalized y x + priceFactor w y * eval (atom c w tau) y x / ScalarBivar.denominator x := by
  have h0 := low hyl hyh hxl hxh
  have h1 := high hyl hyh hxl hxh
  rw [eval_total] at h0 h1
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0
  simp only [↓reduceIte] at h1
  have facts := regionFacts hy hy' hx hx'
  have hb := affine_positive h0 h1 facts.min_le facts.le_max
  have hw := weighted_normalized 40 (by decide) (by decide) hy hy' hx hx'
  apply pos_of_mul_pos_right _ (le_of_lt (mul_pos facts.denom_pos facts.hp_pos))
  rw [mul_add]
  have hcancel : ScalarBivar.denominator x * Moments.h' (1+y) *
      (priceFactor w y * eval (atom c w tau) y x / ScalarBivar.denominator x) =
      priceFactor w y * eval (atom c w tau) y x * Moments.h' (1+y) := by
    field_simp [facts.denom_pos.ne']
  rw [hcancel]
  linarith only [hb, hw]

end
end Riesz10S3.CellCert.WindowPoly

