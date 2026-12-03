import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ep5_first_window_physical_ok :
    PhysicalRowOK .EP5P2 (columnRow ((windows .EP5P2)[0]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
