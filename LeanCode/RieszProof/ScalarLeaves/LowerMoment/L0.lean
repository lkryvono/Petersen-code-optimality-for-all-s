import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.LowerMoment
namespace Riesz10S3.ScalarBivar.Regions.LowerMoment
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.LowerMoment.data (⟨(1/200), (9/50), 0, (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.LowerMoment
