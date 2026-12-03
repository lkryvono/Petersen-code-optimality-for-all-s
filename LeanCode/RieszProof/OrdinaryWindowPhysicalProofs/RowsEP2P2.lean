import RieszProof.OrdinaryPhysicalKernelBridge
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W0
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W1
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W2
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W3
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W4
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W5
import RieszProof.OrdinaryWindowPhysicalProofs.EP2P2W6
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_EP2P2 (w : Window) (hw : w ∈ windows .EP2P2) : PhysicalRowOK .EP2P2 (columnRow w) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
  have allRows : ∀ k : Fin 7, PhysicalRowOK .EP2P2 (columnRow ((windows .EP2P2)[k.val]'k.isLt)) := by
    intro k
    fin_cases k
    · exact physical_EP2P2W0
    · exact physical_EP2P2W1
    · exact physical_EP2P2W2
    · exact physical_EP2P2W3
    · exact physical_EP2P2W4
    · exact physical_EP2P2W5
    · exact physical_EP2P2W6
  exact allRows ⟨j,hj⟩

end
end Riesz10S3.Ordinary
