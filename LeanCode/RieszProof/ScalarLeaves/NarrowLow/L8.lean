import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.NarrowLow
namespace Riesz10S3.ScalarBivar.Regions.NarrowLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf8 : FastRect.leaf IntRegions.NarrowLow.data (⟨(161/400), (4/5), (39/16), (891/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.NarrowLow
