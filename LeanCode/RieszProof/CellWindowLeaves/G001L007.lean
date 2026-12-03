import RieszProof.CellWindowData.G001
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0015. -/
theorem p0015_l0006 : leafPass p0015 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0015. -/
theorem p0015_l0007 : leafPass p0015 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0015. -/
theorem p0015_l0008 : leafPass p0015 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0015. -/
theorem p0015_l0009 : leafPass p0015 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0016. -/
theorem p0016_l0000 : leafPass p0016 [0, 2, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0016. -/
theorem p0016_l0001 : leafPass p0016 [0, 2, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0016. -/
theorem p0016_l0002 : leafPass p0016 [0, 2, 1] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0016. -/
theorem p0016_l0003 : leafPass p0016 [0, 3, 0, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
