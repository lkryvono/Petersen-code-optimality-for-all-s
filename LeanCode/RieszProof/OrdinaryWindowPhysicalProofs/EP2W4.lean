import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EP2W4 : RowOK .EP2 (ofWindow ((windows .EP2)[4]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
