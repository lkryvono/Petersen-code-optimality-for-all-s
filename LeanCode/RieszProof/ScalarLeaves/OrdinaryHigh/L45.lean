import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryHigh
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf45 : FastRect.leaf IntRegions.OrdinaryHigh.data (⟨(257/160), (17/10), (2481/800), (5391/1600)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
