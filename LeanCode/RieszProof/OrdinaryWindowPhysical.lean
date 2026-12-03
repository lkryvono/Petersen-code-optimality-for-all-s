import RieszProof.OrdinaryWindowPhysicalProofs.RowsEC5P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEC5P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEC5P3P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEC5P4
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEC5P5
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP2P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP2P2P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P2P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P3
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P3P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP3P3P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P2P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P3
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P3P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP4P4
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5P2P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5P3
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5P3P2
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP5P5
import RieszProof.OrdinaryWindowPhysicalProofs.RowsEP7
import RieszProof.OrdinaryS2PhysicalWindows
import RieszProof.OrdinaryWindowPhysicalProofs.RowsX
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The original incidence coefficients and root costs agree with the price
row for every one of the 142 registered windows of the thirty-one cells. -/
theorem window_physical_ok (c : Cell) (hc : c ∈ windowCells) (w : Window) (hw : w ∈ windows c) :
    PhysicalRowOK c (columnRow w) := by
  cases c with
  | EC10 => exact False.elim ((by decide +kernel : ¬ Cell.EC10 ∈ windowCells) hc)
  | EC4 => exact False.elim ((by decide +kernel : ¬ Cell.EC4 ∈ windowCells) hc)
  | EC4C4 => exact False.elim ((by decide +kernel : ¬ Cell.EC4C4 ∈ windowCells) hc)
  | EC4C4P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4C4P2 ∈ windowCells) hc)
  | EC4P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P2 ∈ windowCells) hc)
  | EC4P2P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P2P2 ∈ windowCells) hc)
  | EC4P2P2P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P2P2P2 ∈ windowCells) hc)
  | EC4P3 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P3 ∈ windowCells) hc)
  | EC4P3P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P3P2 ∈ windowCells) hc)
  | EC4P3P3 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P3P3 ∈ windowCells) hc)
  | EC4P4 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P4 ∈ windowCells) hc)
  | EC4P4P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P4P2 ∈ windowCells) hc)
  | EC4P5 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P5 ∈ windowCells) hc)
  | EC4P6 => exact False.elim ((by decide +kernel : ¬ Cell.EC4P6 ∈ windowCells) hc)
  | EC5 => exact False.elim ((by decide +kernel : ¬ Cell.EC5 ∈ windowCells) hc)
  | EC5C4 => exact False.elim ((by decide +kernel : ¬ Cell.EC5C4 ∈ windowCells) hc)
  | EC5P2 => exact physicalRows_EC5P2 w hw
  | EC5P2P2 => exact physicalRows_EC5P2P2 w hw
  | EC5P3 => exact False.elim ((by decide +kernel : ¬ Cell.EC5P3 ∈ windowCells) hc)
  | EC5P3P2 => exact physicalRows_EC5P3P2 w hw
  | EC5P4 => exact physicalRows_EC5P4 w hw
  | EC5P5 => exact physicalRows_EC5P5 w hw
  | EC6 => exact False.elim ((by decide +kernel : ¬ Cell.EC6 ∈ windowCells) hc)
  | EC6C4 => exact False.elim ((by decide +kernel : ¬ Cell.EC6C4 ∈ windowCells) hc)
  | EC6P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC6P2 ∈ windowCells) hc)
  | EC6P2P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC6P2P2 ∈ windowCells) hc)
  | EC6P3 => exact False.elim ((by decide +kernel : ¬ Cell.EC6P3 ∈ windowCells) hc)
  | EC6P4 => exact False.elim ((by decide +kernel : ¬ Cell.EC6P4 ∈ windowCells) hc)
  | EC7 => exact False.elim ((by decide +kernel : ¬ Cell.EC7 ∈ windowCells) hc)
  | EC7P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC7P2 ∈ windowCells) hc)
  | EC7P3 => exact False.elim ((by decide +kernel : ¬ Cell.EC7P3 ∈ windowCells) hc)
  | EC8 => exact False.elim ((by decide +kernel : ¬ Cell.EC8 ∈ windowCells) hc)
  | EC8P2 => exact False.elim ((by decide +kernel : ¬ Cell.EC8P2 ∈ windowCells) hc)
  | EC9 => exact False.elim ((by decide +kernel : ¬ Cell.EC9 ∈ windowCells) hc)
  | EP10 => exact False.elim ((by decide +kernel : ¬ Cell.EP10 ∈ windowCells) hc)
  | EP2 => exact physicalRows_EP2 w hw
  | EP2P2 => exact physicalRows_EP2P2 w hw
  | EP2P2P2 => exact physicalRows_EP2P2P2 w hw
  | EP2P2P2P2 => exact physicalRows_EP2P2P2P2 w hw
  | EP2P2P2P2P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP2P2P2P2P2 ∈ windowCells) hc)
  | EP3 => exact physicalRows_EP3 w hw
  | EP3P2 => exact physicalRows_EP3P2 w hw
  | EP3P2P2 => exact physicalRows_EP3P2P2 w hw
  | EP3P2P2P2 => exact physicalRows_EP3P2P2P2 w hw
  | EP3P3 => exact physicalRows_EP3P3 w hw
  | EP3P3P2 => exact physicalRows_EP3P3P2 w hw
  | EP3P3P2P2 => exact physicalRows_EP3P3P2P2 w hw
  | EP3P3P3 => exact False.elim ((by decide +kernel : ¬ Cell.EP3P3P3 ∈ windowCells) hc)
  | EP4 => exact False.elim ((by decide +kernel : ¬ Cell.EP4 ∈ windowCells) hc)
  | EP4P2 => exact physicalRows_EP4P2 w hw
  | EP4P2P2 => exact physicalRows_EP4P2P2 w hw
  | EP4P2P2P2 => exact physicalWindow_of_numeric _ _ (physicalRows_EP4P2P2P2 w hw)
  | EP4P3 => exact physicalWindow_of_numeric _ _ (physicalRows_EP4P3 w hw)
  | EP4P3P2 => exact physicalWindow_of_numeric _ _ (physicalRows_EP4P3P2 w hw)
  | EP4P3P3 => exact False.elim ((by decide +kernel : ¬ Cell.EP4P3P3 ∈ windowCells) hc)
  | EP4P4 => exact physicalWindow_of_numeric _ _ (physicalRows_EP4P4 w hw)
  | EP4P4P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP4P4P2 ∈ windowCells) hc)
  | EP5 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5 w hw)
  | EP5P2 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5P2 w hw)
  | EP5P2P2 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5P2P2 w hw)
  | EP5P3 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5P3 w hw)
  | EP5P3P2 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5P3P2 w hw)
  | EP5P4 => exact False.elim ((by decide +kernel : ¬ Cell.EP5P4 ∈ windowCells) hc)
  | EP5P5 => exact physicalWindow_of_numeric _ _ (physicalRows_EP5P5 w hw)
  | EP6 => exact False.elim ((by decide +kernel : ¬ Cell.EP6 ∈ windowCells) hc)
  | EP6P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP6P2 ∈ windowCells) hc)
  | EP6P2P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP6P2P2 ∈ windowCells) hc)
  | EP6P3 => exact False.elim ((by decide +kernel : ¬ Cell.EP6P3 ∈ windowCells) hc)
  | EP6P4 => exact False.elim ((by decide +kernel : ¬ Cell.EP6P4 ∈ windowCells) hc)
  | EP7 => exact physicalWindow_of_numeric _ _ (physicalRows_EP7 w hw)
  | EP7P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP7P2 ∈ windowCells) hc)
  | EP7P3 => exact False.elim ((by decide +kernel : ¬ Cell.EP7P3 ∈ windowCells) hc)
  | EP8 => exact False.elim ((by decide +kernel : ¬ Cell.EP8 ∈ windowCells) hc)
  | EP8P2 => exact False.elim ((by decide +kernel : ¬ Cell.EP8P2 ∈ windowCells) hc)
  | EP9 => exact False.elim ((by decide +kernel : ¬ Cell.EP9 ∈ windowCells) hc)
  | K13 => exact False.elim ((by decide +kernel : ¬ Cell.K13 ∈ windowCells) hc)
  | P => exact False.elim ((by decide +kernel : ¬ Cell.P ∈ windowCells) hc)
  | Q => exact False.elim ((by decide +kernel : ¬ Cell.Q ∈ windowCells) hc)
  | S0 => exact False.elim ((by decide +kernel : ¬ Cell.S0 ∈ windowCells) hc)
  | S1 => exact False.elim ((by decide +kernel : ¬ Cell.S1 ∈ windowCells) hc)
  | S2 => exact s2_window_physical_ok w hw
  | X => exact physicalWindow_of_numeric _ _ (physicalRows_X w hw)

end
end Riesz10S3.Ordinary
