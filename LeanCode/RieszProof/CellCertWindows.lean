import RieszProof.CellCert
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Riesz10S3.CellCert

private theorem cover {ws : List Window} {a b : ℚ}
    (h : contiguous a b ws = true) {y : ℝ} (hab : (a : ℝ) < b)
    (hl : (a : ℝ) ≤ y) (hr : y ≤ b) :
    ∃ w ∈ ws, (w.lo : ℝ) ≤ y ∧ y ≤ w.hi := by
  induction ws generalizing a with
  | nil =>
    have eq : a = b := of_decide_eq_true h
    exact False.elim ((ne_of_lt hab) (congrArg ((↑) : ℚ → ℝ) eq))
  | cons w ws ih =>
    simp only [contiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, tail⟩ := h
    by_cases inFirst : y ≤ (w.hi : ℝ)
    · exact ⟨w, List.mem_cons_self, hl, inFirst⟩
    · obtain ⟨v, mem, hv⟩ := ih tail ((lt_of_not_ge inFirst).trans_le hr) (le_of_not_ge inFirst)
      exact ⟨v, List.mem_cons_of_mem w mem, hv⟩

/-- Every real exponent parameter in the registered closed interval has a row. -/
theorem exists_window (c : Cell) (hc : c ∈ windowCells) {y : ℝ}
    (lo : (start c : ℝ) ≤ y) (hi : y ≤ ((17 / 10 : ℚ) : ℝ)) :
    ∃ w ∈ windows c, (w.lo : ℝ) ≤ y ∧ y ≤ w.hi := by
  have cont := List.all_eq_true.mp window_inventory.2.2.2.2.2.2 c hc
  apply cover cont _ lo hi
  unfold start
  split_ifs <;> norm_num

theorem row_balance_pos (c : Cell) (hc : c ∈ windowCells)
    (w : Window) (hw : w ∈ windows c) : 0 < balance c w := by
  have valid := List.all_eq_true.mp (List.all_eq_true.mp all_window_balances c hc) w hw
  simp only [windowArithmetic, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.2

/-- The row's seventh-power coefficient is paid at every real point of its window. -/
theorem seventh_payment (c : Cell) (hc : c ∈ windowCells) (w : Window) (hw : w ∈ windows c)
    {y : ℝ} (hl : (w.lo : ℝ) ≤ y) (hr : y ≤ (w.hi : ℝ)) :
    let ρ : ℝ := if w.scaled then y / w.hi else 1
    0 < ρ ∧ ρ ≤ 1 ∧ ((w.seventh : ℝ) / 10 ^ 12) * ρ ≤ min 1 (7*y/5) / 300000 := by
  have valid := List.all_eq_true.mp (List.all_eq_true.mp all_window_balances c hc) w hw
  simp only [windowArithmetic, Bool.and_eq_true, decide_eq_true_eq] at valid
  have lo := valid.1.1.1.1.1
  have step := valid.1.1.1.1.2.1
  have hp := valid.1.1.1.2
  have hlo : (0 : ℝ) < w.lo := by exact_mod_cast lo
  have hstep : (w.lo : ℝ) < w.hi := by exact_mod_cast step
  have hhi := hlo.trans hstep
  have hy := hlo.trans_le hl
  cases hscale : w.scaled
  · simp only [hscale, Bool.false_eq_true, if_false] at hp ⊢
    have b1 : (w.seventh : ℝ) * 300000 / 10^12 ≤ 1 := by exact_mod_cast hp.trans (min_le_left _ _)
    have b2 : (w.seventh : ℝ) * 300000 / 10^12 ≤ 7*(w.lo : ℝ)/5 := by
      exact_mod_cast hp.trans (min_le_right _ _)
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    rw [mul_one, le_div_iff₀ (by norm_num : (0:ℝ) < 300000), le_min_iff]
    constructor <;> linarith
  · simp only [hscale, if_true] at hp ⊢
    have b1 : (w.seventh : ℝ) * 300000 / 10^12 ≤ 1 := by exact_mod_cast hp.trans (min_le_left _ _)
    have b2 : (w.seventh : ℝ) * 300000 / 10^12 ≤ 7*(w.hi : ℝ)/5 := by
      exact_mod_cast hp.trans (min_le_right _ _)
    have rpos := div_pos hy hhi
    have rle : y / (w.hi : ℝ) ≤ 1 := (div_le_one hhi).mpr hr
    refine ⟨rpos, rle, ?_⟩
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 300000), le_min_iff]
    have first := mul_le_mul_of_nonneg_right b1 rpos.le
    have second := mul_le_mul_of_nonneg_right b2 rpos.le
    have cancel : (w.hi : ℝ) * (y / (w.hi : ℝ)) = y := by field_simp [hhi.ne']
    constructor <;> nlinarith only [first, second, rle, cancel]

end Riesz10S3.CellCert
