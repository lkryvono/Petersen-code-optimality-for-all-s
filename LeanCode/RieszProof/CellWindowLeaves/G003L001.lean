import RieszProof.CellWindowData.G003
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0036. -/
theorem p0036_l0002 : leafPass p0036 [0, 2, 1] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0036. -/
theorem p0036_l0003 : leafPass p0036 [0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0036. -/
theorem p0036_l0004 : leafPass p0036 [1] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0037. -/
theorem p0037_l0000 : leafPass p0037 [0, 2, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0037. -/
theorem p0037_l0001 : leafPass p0037 [0, 2, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0037. -/
theorem p0037_l0002 : leafPass p0037 [0, 2, 1] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0037. -/
theorem p0037_l0003 : leafPass p0037 [0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0037. -/
theorem p0037_l0004 : leafPass p0037 [1] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
