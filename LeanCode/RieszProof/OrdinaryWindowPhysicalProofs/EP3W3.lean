import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EP3W3 : RowOK .EP3 (ofWindow ((windows .EP3)[3]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
