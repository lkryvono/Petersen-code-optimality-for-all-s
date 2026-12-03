import RieszProof.CellWindowData.G022
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0222. -/
theorem p0222_l0000 : leafPass p0222 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0223. -/
theorem p0223_l0000 : leafPass p0223 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0224. -/
theorem p0224_l0000 : leafPass p0224 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0225. -/
theorem p0225_l0000 : leafPass p0225 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0226. -/
theorem p0226_l0000 : leafPass p0226 [0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0226. -/
theorem p0226_l0001 : leafPass p0226 [0, 3, 0, 2] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0226. -/
theorem p0226_l0002 : leafPass p0226 [0, 3, 0, 3] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0226. -/
theorem p0226_l0003 : leafPass p0226 [0, 3, 1, 2] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
