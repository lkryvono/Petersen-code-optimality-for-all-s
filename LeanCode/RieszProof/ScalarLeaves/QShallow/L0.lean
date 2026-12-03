import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QShallow
namespace Riesz10S3.ScalarBivar.Regions.QShallow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf0 : FastRect.leaf IntRegions.QShallow.data (⟨(1/200), (341/400), (4563/1250), (20901/5000)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QShallow
