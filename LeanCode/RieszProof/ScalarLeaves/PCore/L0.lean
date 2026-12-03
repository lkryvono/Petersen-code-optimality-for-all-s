import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.PCore
namespace Riesz10S3.ScalarBivar.Regions.PCore
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.PCore.data (⟨(1/200), (17/10), (33/50), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.PCore
