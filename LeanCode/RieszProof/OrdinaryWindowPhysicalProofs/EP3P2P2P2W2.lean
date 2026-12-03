import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem physical_EP3P2P2P2W2 : RowOK .EP3P2P2P2 (ofWindow ((windows .EP3P2P2P2)[2]'(by decide +kernel))) := by decide +kernel

end
end Riesz10S3.Ordinary
