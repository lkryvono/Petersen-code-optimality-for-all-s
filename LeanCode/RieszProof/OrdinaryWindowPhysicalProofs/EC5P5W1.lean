import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EC5P5W1 : PhysicalRowOK .EC5P5 (columnRow ((windows .EC5P5)[1]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
