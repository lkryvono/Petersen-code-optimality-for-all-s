import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QShallow
namespace Riesz10S3.ScalarBivar.Regions.QShallow
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf2 : FastRect.leaf IntRegions.QShallow.data (⟨(341/400), (17/10), (4563/1250), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QShallow
