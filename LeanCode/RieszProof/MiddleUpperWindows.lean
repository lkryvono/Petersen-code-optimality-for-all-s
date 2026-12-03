import RieszProof.MiddleWindowDispatch
import RieszProof.OrdinaryBand
import RieszProof.OrdinaryRows

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments WindowPoly

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The original lower supports imply the uniform nonslab floor, including the endpoints. -/
private theorem all_nonslab_lower :
    nonslab.all (fun c => decide (∀ i j : Fin 10, i ≠ j →
      -43 * ((denominatorFor c : ℕ):ℤ) ≤ 50 * (intervalsFor c i j).1)) = true := by
  decide +kernel

theorem nonslab_physical_floor {c : Cell} (hc : c ∈ nonslab) {X : Cloud}
    (hin : InCell (denominatorFor c) (intervalsFor c) X) :
    ∀ i j, i ≠ j → -43/50 ≤ inner ℝ (X i) (X j) := by
  have hf := of_decide_eq_true (List.all_eq_true.mp all_nonslab_lower c hc)
  have hp : ∀ c : Cell, 0 < denominatorFor c := by intro v; cases v <;> decide +kernel
  intro i j hij
  have h := hf i j hij
  have h' : (-43:ℝ)*(denominatorFor c) ≤ 50*((intervalsFor c i j).1:ℝ) := by exact_mod_cast h
  have hlo := (hin i j hij).1
  exact le_of_mul_le_mul_right (by linarith only [h',hlo]) (show 0 < ((denominatorFor c):ℝ) by exact_mod_cast hp c)

theorem nonslab_margin {c : Cell} (hc : c ∈ nonslab) {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell (denominatorFor c) (intervalsFor c) X) : 0.00045 < energyE X-45/2 := by
  have hm := of_decide_eq_true (List.all_eq_true.mp margin_minima.2.1 c hc)
  have hm' : ((62214615/137438953472:Rat):ℝ) ≤ (margin c:ℝ) := Rat.cast_le.mpr hm
  have hx := margin_of_inCell c (nonslab_subset_noncore hc) X hX.1 hin
  norm_num at hm'
  linarith only [hm',hx]

/-- Window subcase of A14: the finite original cell bounds give the cap and harmonic margin,
and a real exponent selects its window via the certified closed interval coverage. -/
theorem ordinary_window_family (C9 : CertifiedWindowPrices) {c : Cell} (hc : c ∈ windowCells)
    (hns : c ∈ nonslab) {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (hpay : ∀ w ∈ windows c, WindowPayment c w X) : False := by
  have hlo : 0.005 ≤ y := le_trans (by norm_num) lo
  have cap := ordinary_dot_cap_of_margin hlo hi hX hn hw (nonslab_margin hns hX hin)
    (nonslab_physical_floor hns hin)
  have hstart : (start c:ℝ) ≤ y := by
    unfold start; split_ifs <;> norm_num <;> linarith only [lo]
  exact registered_window_exclusion C9 hc hX hn hin (fun i j hij => (cap i j hij.ne).le)
    hlo hi hstart hw hpay

end Riesz10S3.Middle