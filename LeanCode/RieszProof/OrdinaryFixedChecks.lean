import RieszProof.OrdinaryPhysicalKernelBridge
import RieszProof.MiddleFixedRows
import RieszProof.OrdinaryFixedNumeric0
import RieszProof.OrdinaryFixedNumeric1
import RieszProof.OrdinaryFixedNumeric2

/-! All original physical C8 row coefficients and class payments. -/
namespace Riesz10S3.Ordinary
open CellCert

theorem fixed_physical_ok (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) :
    PhysicalRowOK c (Middle.fixedData c).1 := by
  apply (physicalRowOK_iff_numeric c _).2
  cases c
  case EC5P3P2 => exact PhysicalKernel.fixedEC5P3P2
  case EP2 => exact PhysicalKernel.fixedEP2
  case EP2P2 => exact PhysicalKernel.fixedEP2P2
  case EP2P2P2 => exact PhysicalKernel.fixedEP2P2P2
  case EP2P2P2P2 => exact PhysicalKernel.fixedEP2P2P2P2
  case EP2P2P2P2P2 => exact PhysicalKernel.fixedEP2P2P2P2P2
  case EP3P2P2 => exact PhysicalKernel.fixedEP3P2P2
  case EP3P3P2P2 => exact PhysicalKernel.fixedEP3P3P2P2
  case EP4P3 => exact PhysicalKernel.fixedEP4P3
  case EP5 => exact PhysicalKernel.fixedEP5
  case EP5P2P2 => exact PhysicalKernel.fixedEP5P2P2
  case EP5P3 => exact PhysicalKernel.fixedEP5P3
  case EP5P3P2 => exact PhysicalKernel.fixedEP5P3P2
  case S2 => exact PhysicalKernel.fixedS2
  case EP5P2 => exact PhysicalKernel.fixedEP5P2
  all_goals exfalso; revert hc; decide +kernel

#print axioms fixed_physical_ok

end Riesz10S3.Ordinary
