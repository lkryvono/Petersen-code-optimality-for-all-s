import RieszProof.OrdinaryPhysicalKernel
import RieszProof.CellCertFixedEC5P3P2
import RieszProof.CellCertFixedEP2
import RieszProof.CellCertFixedEP2P2
import RieszProof.CellCertFixedEP2P2P2
import RieszProof.CellCertFixedEP2P2P2P2

/-! Physical edge and charge checks against five original C8 rows. -/
namespace Riesz10S3.Ordinary.PhysicalKernel
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fixedEC5P3P2 : RowOK .EC5P3P2 FixedEC5P3P2.row := by decide +kernel

theorem fixedEP2 : RowOK .EP2 FixedEP2.row := by decide +kernel

theorem fixedEP2P2 : RowOK .EP2P2 FixedEP2P2.row := by decide +kernel

theorem fixedEP2P2P2 : RowOK .EP2P2P2 FixedEP2P2P2.row := by decide +kernel

theorem fixedEP2P2P2P2 : RowOK .EP2P2P2P2 FixedEP2P2P2P2.row := by decide +kernel

end Riesz10S3.Ordinary.PhysicalKernel
