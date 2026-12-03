import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.FullBand
namespace Riesz10S3.ScalarBivar.Regions.FullBand
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf5 : FastRect.leaf IntRegions.FullBand.data (⟨(109/800), (9/50), (471/400), (471/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.FullBand
