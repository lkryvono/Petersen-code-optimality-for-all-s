import RieszProof.CellWindowData.G077
import RieszProof.CellWindowData.G078
import RieszProof.CellWindowData.G079
import RieszProof.CellWindowData.G080
import RieszProof.CellWindowData.G081

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W1
def row : Window := (windows .EP5P3)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0779, p0781, p0783, p0785, p0787, p0789, p0791, p0793, p0795, p0797, p0799, p0801, p0803, p0805, p0807, p0809, p0811, p0813, p0815, p0817] t else ![p0778, p0780, p0782, p0784, p0786, p0788, p0790, p0792, p0794, p0796, p0798, p0800, p0802, p0804, p0806, p0808, p0810, p0812, p0814, p0816] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W1

end
end Riesz10S3.CellCert.WindowPoly
