import RieszProof.CellWindowData.G002
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0020. -/
theorem p0020_l0008 : leafPass p0020 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0020. -/
theorem p0020_l0009 : leafPass p0020 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0000 : leafPass p0021 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0001 : leafPass p0021 [0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0002 : leafPass p0021 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0003 : leafPass p0021 [0, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0004 : leafPass p0021 [0, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0021. -/
theorem p0021_l0005 : leafPass p0021 [1, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
