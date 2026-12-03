import RieszProof.CellWindowData.G046
import RieszProof.CellWindowData.G047
import RieszProof.CellWindowData.G048

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W3
def row : Window := (windows .EP3P3P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0469, p0471, p0473, p0475, p0477, p0479, p0481, p0483, p0485] t else ![p0468, p0470, p0472, p0474, p0476, p0478, p0480, p0482, p0484] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2P2 row t.val u = true := by decide +kernel
end EP3P3P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
