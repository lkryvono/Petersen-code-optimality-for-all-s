import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryHigh
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf39 : FastRect.leaf IntRegions.OrdinaryHigh.data (⟨(121/80), (17/10), (513/200), (2481/800)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
