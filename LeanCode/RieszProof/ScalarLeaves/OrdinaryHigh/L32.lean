import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryHigh
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf32 : FastRect.leaf IntRegions.OrdinaryHigh.data (⟨(439/320), (227/160), (5391/1600), (11211/3200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
