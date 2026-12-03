import RieszProof.OrdinaryPhysicalKernel
import RieszProof.CellCertFixedEP5P2P2
import RieszProof.CellCertFixedEP5P3
import RieszProof.CellCertFixedEP5P3P2
import RieszProof.CellCertFixedS2
import RieszProof.CellCertFixedEP5P2

/-! Physical edge and charge checks against five original C8 rows. -/
namespace Riesz10S3.Ordinary.PhysicalKernel
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fixedEP5P2P2 : RowOK .EP5P2P2 FixedEP5P2P2.row := by decide +kernel

theorem fixedEP5P3 : RowOK .EP5P3 FixedEP5P3.row := by decide +kernel

theorem fixedEP5P3P2 : RowOK .EP5P3P2 FixedEP5P3P2.row := by decide +kernel

theorem fixedS2 : RowOK .S2 FixedS2.row := by decide +kernel

theorem fixedEP5P2 : RowOK .EP5P2 FixedEP5P2.row := by decide +kernel

end Riesz10S3.Ordinary.PhysicalKernel
