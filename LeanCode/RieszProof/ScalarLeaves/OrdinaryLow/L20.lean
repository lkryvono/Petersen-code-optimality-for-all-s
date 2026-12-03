import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryLow
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf20 : FastRect.leaf IntRegions.OrdinaryLow.data (⟨(121/800), (1/5), (291/80), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryLow
