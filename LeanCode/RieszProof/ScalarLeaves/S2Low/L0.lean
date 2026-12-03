import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.S2Low
namespace Riesz10S3.ScalarBivar.Regions.S2Low
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.S2Low.data (⟨(1/200), (5/7), 0, (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.S2Low
