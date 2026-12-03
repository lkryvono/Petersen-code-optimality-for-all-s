import RieszProof.OrdinaryPhysicalKernelBridge
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P3P2W0
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P3P2W1
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P3P2W2
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P3P2W3
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_EC5P3P2 (w : Window) (hw : w ∈ windows .EC5P3P2) : PhysicalRowOK .EC5P3P2 (columnRow w) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
  have allRows : ∀ k : Fin 4, PhysicalRowOK .EC5P3P2 (columnRow ((windows .EC5P3P2)[k.val]'k.isLt)) := by
    intro k
    fin_cases k
    · exact physical_EC5P3P2W0
    · exact physical_EC5P3P2W1
    · exact physical_EC5P3P2W2
    · exact physical_EC5P3P2W3
  exact allRows ⟨j,hj⟩

end
end Riesz10S3.Ordinary
