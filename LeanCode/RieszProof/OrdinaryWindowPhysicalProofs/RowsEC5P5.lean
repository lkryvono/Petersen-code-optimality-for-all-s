import RieszProof.OrdinaryPhysicalKernelBridge
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P5W0
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P5W1
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P5W2
import RieszProof.OrdinaryWindowPhysicalProofs.EC5P5W3
namespace Riesz10S3.Ordinary
open CellCert WindowPoly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem physicalRows_EC5P5 (w : Window) (hw : w ∈ windows .EC5P5) : PhysicalRowOK .EC5P5 (columnRow w) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
  have allRows : ∀ k : Fin 4, PhysicalRowOK .EC5P5 (columnRow ((windows .EC5P5)[k.val]'k.isLt)) := by
    intro k
    fin_cases k
    · exact physical_EC5P5W0
    · exact physical_EC5P5W1
    · exact physical_EC5P5W2
    · exact physical_EC5P5W3
  exact allRows ⟨j,hj⟩

end
end Riesz10S3.Ordinary
