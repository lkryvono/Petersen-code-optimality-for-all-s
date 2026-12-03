import RieszProof.CellWindowData.G023
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0000 : leafPass p0230 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0001 : leafPass p0230 [0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0002 : leafPass p0230 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0003 : leafPass p0230 [0, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0004 : leafPass p0230 [0, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0005 : leafPass p0230 [1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0006 : leafPass p0230 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0230. -/
theorem p0230_l0007 : leafPass p0230 [1, 3, 0, 3] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
