import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EC5P3P2W2 : PhysicalRowOK .EC5P3P2 (columnRow ((windows .EC5P3P2)[2]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
