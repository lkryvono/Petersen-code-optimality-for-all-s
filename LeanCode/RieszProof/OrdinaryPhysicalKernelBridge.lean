import RieszProof.OrdinaryPhysicalKernel
import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert
theorem physicalRowOK_iff_numeric (c : Cell) (r : FixedRow) :
    PhysicalRowOK c r ↔ PhysicalKernel.RowOK c r := Iff.rfl
theorem physicalWindow_of_numeric (c : Cell) (w : Window)
    (ok : PhysicalKernel.RowOK c (PhysicalKernel.ofWindow w)) :
    PhysicalRowOK c (WindowPoly.columnRow w) := ok
end Riesz10S3.Ordinary
