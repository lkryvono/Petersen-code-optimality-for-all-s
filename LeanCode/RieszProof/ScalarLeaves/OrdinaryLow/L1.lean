import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryLow
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf1 : FastRect.leaf IntRegions.OrdinaryLow.data (⟨(1/200), (47/1600), (597/400), (513/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryLow
