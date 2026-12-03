import RieszProof.CellWindowData.G001
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0018. -/
theorem p0018_l0012 : leafPass p0018 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0018. -/
theorem p0018_l0013 : leafPass p0018 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0018. -/
theorem p0018_l0014 : leafPass p0018 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0019. -/
theorem p0019_l0000 : leafPass p0019 [0, 2, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0019. -/
theorem p0019_l0001 : leafPass p0019 [0, 2, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0019. -/
theorem p0019_l0002 : leafPass p0019 [0, 2, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0019. -/
theorem p0019_l0003 : leafPass p0019 [0, 2, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0019. -/
theorem p0019_l0004 : leafPass p0019 [0, 3, 0, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
