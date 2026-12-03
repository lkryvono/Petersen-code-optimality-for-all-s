import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QDeep
namespace Riesz10S3.ScalarBivar.Regions.QDeep
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.QDeep.data (⟨(1/200), (17/10), (21/50), (33/50)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QDeep
