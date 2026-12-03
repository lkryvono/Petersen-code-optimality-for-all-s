import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.NarrowHigh
namespace Riesz10S3.ScalarBivar.Regions.NarrowHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf2 : FastRect.leaf IntRegions.NarrowHigh.data (⟨(4/5), (5/4), (39/16), (891/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.NarrowHigh
