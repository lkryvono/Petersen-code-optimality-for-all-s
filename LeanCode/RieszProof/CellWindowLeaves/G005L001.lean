import RieszProof.CellWindowData.G005
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0050. -/
theorem p0050_l0008 : leafPass p0050 [1, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0050. -/
theorem p0050_l0009 : leafPass p0050 [1, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0050. -/
theorem p0050_l0010 : leafPass p0050 [1, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0050. -/
theorem p0050_l0011 : leafPass p0050 [1, 3, 1, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0051. -/
theorem p0051_l0000 : leafPass p0051 [0, 2, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0051. -/
theorem p0051_l0001 : leafPass p0051 [0, 2, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0051. -/
theorem p0051_l0002 : leafPass p0051 [0, 2, 1] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0051. -/
theorem p0051_l0003 : leafPass p0051 [0, 3, 0, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
