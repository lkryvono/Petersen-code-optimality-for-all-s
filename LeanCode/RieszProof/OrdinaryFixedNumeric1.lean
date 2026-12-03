import RieszProof.OrdinaryPhysicalKernel
import RieszProof.CellCertFixedEP2P2P2P2P2
import RieszProof.CellCertFixedEP3P2P2
import RieszProof.CellCertFixedEP3P3P2P2
import RieszProof.CellCertFixedEP4P3
import RieszProof.CellCertFixedEP5

/-! Physical edge and charge checks against five original C8 rows. -/
namespace Riesz10S3.Ordinary.PhysicalKernel
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fixedEP2P2P2P2P2 : RowOK .EP2P2P2P2P2 FixedEP2P2P2P2P2.row := by decide +kernel

theorem fixedEP3P2P2 : RowOK .EP3P2P2 FixedEP3P2P2.row := by decide +kernel

theorem fixedEP3P3P2P2 : RowOK .EP3P3P2P2 FixedEP3P3P2P2.row := by decide +kernel

theorem fixedEP4P3 : RowOK .EP4P3 FixedEP4P3.row := by decide +kernel

theorem fixedEP5 : RowOK .EP5 FixedEP5.row := by decide +kernel

end Riesz10S3.Ordinary.PhysicalKernel
