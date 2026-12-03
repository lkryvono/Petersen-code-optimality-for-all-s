import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_EP7 (w : Window) (hw : w ∈ windows .EP7) :
    RowOK .EP7 (ofWindow w) := by
  have all : ∀ w ∈ windows .EP7, RowOK .EP7 (ofWindow w) := by decide +kernel
  exact all w hw
end
end Riesz10S3.Ordinary
