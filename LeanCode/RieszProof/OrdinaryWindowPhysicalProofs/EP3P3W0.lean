import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EP3P3W0 : RowOK .EP3P3 (ofWindow ((windows .EP3P3)[0]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
