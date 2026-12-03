import RieszProof.OrdinaryPhysicalKernelBridge
import RieszProof.OrdinaryWindowPhysicalProofs.EP3W0
import RieszProof.OrdinaryWindowPhysicalProofs.EP3W1
import RieszProof.OrdinaryWindowPhysicalProofs.EP3W2
import RieszProof.OrdinaryWindowPhysicalProofs.EP3W3
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_EP3 (w : Window) (hw : w ∈ windows .EP3) : PhysicalRowOK .EP3 (columnRow w) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
  have allRows : ∀ k : Fin 4, PhysicalRowOK .EP3 (columnRow ((windows .EP3)[k.val]'k.isLt)) := by
    intro k
    fin_cases k
    · exact physical_EP3W0
    · exact physical_EP3W1
    · exact physical_EP3W2
    · exact physical_EP3W3
  exact allRows ⟨j,hj⟩

end
end Riesz10S3.Ordinary
