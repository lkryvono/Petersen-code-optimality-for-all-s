import RieszProof.CellWindowData.G067
import RieszProof.CellWindowData.G068
import RieszProof.CellWindowData.G069
import RieszProof.CellWindowData.G070

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W6
def row : Window := (windows .EP5P2P2)[6]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0673, p0675, p0677, p0679, p0681, p0683, p0685, p0687, p0689, p0691, p0693, p0695, p0697, p0699, p0701] t else ![p0672, p0674, p0676, p0678, p0680, p0682, p0684, p0686, p0688, p0690, p0692, p0694, p0696, p0698, p0700] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W6

end
end Riesz10S3.CellCert.WindowPoly
