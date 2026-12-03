import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.NarrowLow
namespace Riesz10S3.ScalarBivar.Regions.NarrowLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf6 : FastRect.leaf IntRegions.NarrowLow.data (⟨(161/400), (481/800), (1143/800), (39/16)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.NarrowLow
