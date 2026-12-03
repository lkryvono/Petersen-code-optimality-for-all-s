import RieszProof.CellWindowData.G023
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0234. -/
theorem p0234_l0000 : leafPass p0234 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0235. -/
theorem p0235_l0000 : leafPass p0235 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0000 : leafPass p0236 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0001 : leafPass p0236 [0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0002 : leafPass p0236 [0, 3, 0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0003 : leafPass p0236 [0, 3, 0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0004 : leafPass p0236 [0, 3, 0, 3, 1, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0236. -/
theorem p0236_l0005 : leafPass p0236 [0, 3, 0, 3, 1, 3] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
