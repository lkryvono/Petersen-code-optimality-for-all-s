import RieszProof.SlabOrderedPayment
import RieszProof.OrdinaryS2PhysicalWindows
import RieszProof.OrdinaryRows
import RieszProof.MiddleWindowApplication

noncomputable section
namespace Riesz10S3.Slabs
open CellCert CellCert.WindowPoly Finset

/-- The published S2 cell pays every column of each of the five actual windows. -/
theorem s2_window_payment {X : Cloud} (hX : IsConfiguration X) (w : Window) (hw : w ∈ windows .S2)
    (hslack : 6*(0.00094:ℝ) ≤ CAP.Wsos.dsum3
      (HarmonicRetained.triangleSlack N10Cert.S2.cert N10Cert.S2.lab X)) : Middle.WindowPayment .S2 w X := by
  have hrows : (windows .S2).all (fun row => decide (0 < row.fraction)) = true := by decide +kernel
  have haq : (0:ℚ) < w.fraction := of_decide_eq_true (List.all_eq_true.mp hrows w hw)
  have ha : (0:ℝ) < ((columnRow w).a:ℝ) := by change 0 < (w.fraction:ℝ); exact_mod_cast haq
  have h := Ordinary.physical_payment .S2 (by decide) (columnRow w) (Ordinary.s2_window_physical_ok w hw)
    ha X hX (δ := 0.00094) hslack
  have hr : ((reserve .S2):ℝ) = 0.00094 := by norm_num [reserve]
  unfold Middle.WindowPayment
  rw [hr]
  exact h

end Riesz10S3.Slabs

