import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryLow
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf8 : FastRect.leaf IntRegions.OrdinaryLow.data (⟨(5/64), (41/400), (1623/800), (513/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryLow
