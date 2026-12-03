import RieszProof.CellWindowData.G089
import RieszProof.CellWindowData.G090
import RieszProof.CellWindowData.G091
import RieszProof.CellWindowData.G092
import RieszProof.CellWindowData.G093

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W4
def row : Window := (windows .EP5P3)[4]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0899, p0901, p0903, p0905, p0907, p0909, p0911, p0913, p0915, p0917, p0919, p0921, p0923, p0925, p0927, p0929, p0931, p0933, p0935, p0937] t else ![p0898, p0900, p0902, p0904, p0906, p0908, p0910, p0912, p0914, p0916, p0918, p0920, p0922, p0924, p0926, p0928, p0930, p0932, p0934, p0936] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W4

end
end Riesz10S3.CellCert.WindowPoly
