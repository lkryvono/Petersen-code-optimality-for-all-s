import RieszProof.CellWindowData.G085
import RieszProof.CellWindowData.G086
import RieszProof.CellWindowData.G087
import RieszProof.CellWindowData.G088
import RieszProof.CellWindowData.G089

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W3
def row : Window := (windows .EP5P3)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0859, p0861, p0863, p0865, p0867, p0869, p0871, p0873, p0875, p0877, p0879, p0881, p0883, p0885, p0887, p0889, p0891, p0893, p0895, p0897] t else ![p0858, p0860, p0862, p0864, p0866, p0868, p0870, p0872, p0874, p0876, p0878, p0880, p0882, p0884, p0886, p0888, p0890, p0892, p0894, p0896] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W3

end
end Riesz10S3.CellCert.WindowPoly
