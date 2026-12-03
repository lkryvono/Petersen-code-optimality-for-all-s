import RieszProof.CellWindowData.G022
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0002 : leafPass p0227 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0003 : leafPass p0227 [0, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0004 : leafPass p0227 [0, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0005 : leafPass p0227 [1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0006 : leafPass p0227 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0007 : leafPass p0227 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0008 : leafPass p0227 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0227. -/
theorem p0227_l0009 : leafPass p0227 [1, 3, 1, 3] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
