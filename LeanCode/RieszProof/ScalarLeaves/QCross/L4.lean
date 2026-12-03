import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QCross
namespace Riesz10S3.ScalarBivar.Regions.QCross
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf4 : FastRect.leaf IntRegions.QCross.data (⟨(343/800), (341/400), (99/50), (669/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QCross
