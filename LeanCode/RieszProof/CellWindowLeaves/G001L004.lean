import RieszProof.CellWindowData.G001
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0002 : leafPass p0013 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0003 : leafPass p0013 [0, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0004 : leafPass p0013 [0, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0005 : leafPass p0013 [1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0006 : leafPass p0013 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0007 : leafPass p0013 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0008 : leafPass p0013 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0013. -/
theorem p0013_l0009 : leafPass p0013 [1, 3, 1, 3] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
