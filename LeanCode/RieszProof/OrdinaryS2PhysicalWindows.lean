import RieszProof.OrdinaryPhysicalData
import RieszProof.CellCertWindowPoly

namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem s2_window_physical_ok (w : Window) (hw : w ∈ windows .S2) :
    PhysicalRowOK .S2 (columnRow w) := by
  have all : ∀ w ∈ windows .S2, PhysicalRowOK .S2 (columnRow w) := by decide +kernel
  exact all w hw

end
end Riesz10S3.Ordinary
