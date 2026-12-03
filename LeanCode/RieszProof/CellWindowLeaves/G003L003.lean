import RieszProof.CellWindowData.G003
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0039. -/
theorem p0039_l0003 : leafPass p0039 [0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0039. -/
theorem p0039_l0004 : leafPass p0039 [1] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
