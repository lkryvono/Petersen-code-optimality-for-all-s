import RieszProof.CellWindowData.G023
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0231. -/
theorem p0231_l0006 : leafPass p0231 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0231. -/
theorem p0231_l0007 : leafPass p0231 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0231. -/
theorem p0231_l0008 : leafPass p0231 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0231. -/
theorem p0231_l0009 : leafPass p0231 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0232. -/
theorem p0232_l0000 : leafPass p0232 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0232. -/
theorem p0232_l0001 : leafPass p0232 [0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0232. -/
theorem p0232_l0002 : leafPass p0232 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0232. -/
theorem p0232_l0003 : leafPass p0232 [0, 3, 1, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
