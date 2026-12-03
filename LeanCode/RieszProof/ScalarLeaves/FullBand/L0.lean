import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.FullBand
namespace Riesz10S3.ScalarBivar.Regions.FullBand
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.FullBand.data (⟨(1/200), (37/400), 0, (471/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.FullBand
