import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.OrdinaryHigh
namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf36 : FastRect.leaf IntRegions.OrdinaryHigh.data (⟨(227/160), (469/320), (11211/3200), (291/80)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
