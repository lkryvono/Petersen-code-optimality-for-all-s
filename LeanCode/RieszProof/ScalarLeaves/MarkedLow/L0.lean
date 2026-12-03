import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.MarkedLow
namespace Riesz10S3.ScalarBivar.Regions.MarkedLow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.MarkedLow.data (⟨(1/200), (1/5), (891/200), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.MarkedLow
