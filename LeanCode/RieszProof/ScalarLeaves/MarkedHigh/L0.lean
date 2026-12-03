import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.MarkedHigh
namespace Riesz10S3.ScalarBivar.Regions.MarkedHigh
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.MarkedHigh.data (⟨(1/5), (17/10), (891/200), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.MarkedHigh
