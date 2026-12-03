import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QCross
namespace Riesz10S3.ScalarBivar.Regions.QCross
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf7 : FastRect.leaf IntRegions.QCross.data (⟨(341/400), (1021/800), (669/200), (471/100)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QCross
