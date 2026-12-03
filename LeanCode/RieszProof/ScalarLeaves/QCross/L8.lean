import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QCross
namespace Riesz10S3.ScalarBivar.Regions.QCross
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf8 : FastRect.leaf IntRegions.QCross.data (⟨(1021/800), (17/10), (669/200), (1611/400)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QCross
