import RieszProof.CellWindowData.G002
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0004 : leafPass p0028 [0, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0005 : leafPass p0028 [1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0006 : leafPass p0028 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0007 : leafPass p0028 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0008 : leafPass p0028 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0028. -/
theorem p0028_l0009 : leafPass p0028 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0029. -/
theorem p0029_l0000 : leafPass p0029 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0029. -/
theorem p0029_l0001 : leafPass p0029 [0, 3, 0, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
