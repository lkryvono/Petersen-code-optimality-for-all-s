import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EC5P4W3 : PhysicalRowOK .EC5P4 (columnRow ((windows .EC5P4)[3]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
