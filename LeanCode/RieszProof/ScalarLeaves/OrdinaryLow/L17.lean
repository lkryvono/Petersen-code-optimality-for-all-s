import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryLow
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf17 : FastRect.leaf IntRegions.OrdinaryLow.data (⟨(41/400), (121/800), (513/200), (291/80)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryLow
