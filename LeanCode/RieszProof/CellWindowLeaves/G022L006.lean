import RieszProof.CellWindowData.G022
import RieszProof.CellCertWindowLeaf
namespace Riesz10S3.CellCert.WindowPoly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Closed dyadic leaf of the rectangle proposed for p0228. -/
theorem p0228_l0000 : leafPass p0228 [] = true := by decide +kernel

/-- Closed dyadic leaf of the rectangle proposed for p0229. -/
theorem p0229_l0000 : leafPass p0229 [] = true := by decide +kernel

end Riesz10S3.CellCert.WindowPoly
