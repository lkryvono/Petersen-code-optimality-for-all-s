import RieszProof.CellWindowData.G003
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0030. -/
theorem p0030_l0000 : leafPass p0030 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0031. -/
theorem p0031_l0000 : leafPass p0031 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0032. -/
theorem p0032_l0000 : leafPass p0032 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0033. -/
theorem p0033_l0000 : leafPass p0033 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0034. -/
theorem p0034_l0000 : leafPass p0034 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0035. -/
theorem p0035_l0000 : leafPass p0035 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0036. -/
theorem p0036_l0000 : leafPass p0036 [0, 2, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0036. -/
theorem p0036_l0001 : leafPass p0036 [0, 2, 0, 3] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
