import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EC5P2P2W1 : PhysicalRowOK .EC5P2P2 (columnRow ((windows .EC5P2P2)[1]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
