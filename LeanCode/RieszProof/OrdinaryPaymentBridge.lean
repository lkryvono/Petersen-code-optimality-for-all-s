import RieszProof.OrdinaryRows
import RieszProof.MiddleWindowApplication

noncomputable section
namespace Riesz10S3.Ordinary
open Finset S3N10 CellCert

private theorem window_noncore (c : Cell) (hc : c ∈ windowCells) : c ∈ noncore :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    windowCells.all (fun k => decide (k ∈ noncore)) = true) c hc)

private theorem fixed_noncore (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) : c ∈ noncore :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    (lowerFixed ++ [Cell.EP5P2]).all (fun k => decide (k ∈ noncore)) = true) c hc)

private theorem columnCost_eq (c : Cell) (r : FixedRow) : columnCost c r = Middle.fixedCharge c r := by
  unfold columnCost Middle.fixedCharge
  rfl

theorem window_payment {c : Cell} (hc : c ∈ windowCells) {w : Window} (hw : w ∈ windows c)
    (ok : PhysicalRowOK c (WindowPoly.columnRow w)) {X : Cloud} (hX : IsConfiguration X)
    (hslack : 6*(reserve c:ℝ) ≤ CAP.Wsos.dsum3 (HarmonicRetained.triangleSlack c.cert c.lab X)) :
    Middle.WindowPayment c w X := by
  have hvalid := List.all_eq_true.mp (List.all_eq_true.mp all_window_balances c hc) w hw
  simp only [windowArithmetic, Bool.and_eq_true,decide_eq_true_eq] at hvalid
  have hpos : 0 < (w.fraction:ℝ) := by exact_mod_cast hvalid.1.1.1.1.2.2.1
  simpa only [Middle.WindowPayment, columnCost_eq, WindowPoly.columnRow] using physical_payment c (window_noncore c hc)
    (WindowPoly.columnRow w) ok hpos X hX hslack

theorem fixed_payment_of_ok {c : Cell} (hc : c ∈ lowerFixed ++ [.EP5P2])
    (ok : PhysicalRowOK c (Middle.fixedData c).1) {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell (denominatorFor c) (intervalsFor c) X) :
    let r := (Middle.fixedData c).1
    (r.a:ℝ)*(margin c:ℝ) + CellP.pairSum (Middle.fixedColumnsValue c r X) -
      (Middle.fixedCharge c r:ℝ) ≤ (r.a:ℝ)*Moments.harmonicGap X := by
  have hpos : (0:ℝ) < (Middle.fixedData c).1.a := by
    exact_mod_cast (Middle.fixed_registered c hc).1.2.2.2.1.1
  simpa only [add_zero,columnCost_eq] using physical_payment c (fixed_noncore c hc) _ ok hpos X hX
    (δ:=0) (by simpa only [mul_zero] using zero_slack c X hX hin)

#print axioms window_payment
#print axioms fixed_payment_of_ok

end Riesz10S3.Ordinary