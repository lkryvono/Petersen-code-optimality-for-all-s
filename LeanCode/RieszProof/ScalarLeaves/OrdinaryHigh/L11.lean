import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryHigh
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf11 : FastRect.leaf IntRegions.OrdinaryHigh.data (⟨(23/40), (61/80), (2481/800), (291/80)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
