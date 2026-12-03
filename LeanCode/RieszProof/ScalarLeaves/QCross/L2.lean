import RieszProof.CellCertFastRect
import RieszProof.ScalarIntRegions.QCross
namespace Riesz10S3.ScalarBivar.Regions.QCross
open CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem leaf2 : FastRect.leaf IntRegions.QCross.data (⟨(1/200), (347/1600), (2403/800), (669/200)⟩ : Rect.Box) = true := by decide +kernel
end Riesz10S3.ScalarBivar.Regions.QCross
