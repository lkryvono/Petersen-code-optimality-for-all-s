import RieszProof.OrdinaryPhysicalKernel
namespace Riesz10S3.Ordinary
open CellCert PhysicalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_X (w : Window) (hw : w ∈ windows .X) :
    RowOK .X (ofWindow w) := by
  have all : ∀ w ∈ windows .X, RowOK .X (ofWindow w) := by decide +kernel
  exact all w hw
end
end Riesz10S3.Ordinary
