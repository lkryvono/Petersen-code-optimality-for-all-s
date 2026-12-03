import RieszProof.CellWindowData.G073

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W8
def row : Window := (windows .EP5P2P2)[8]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0733, p0733, p0733, p0735, p0735, p0737, p0737, p0737, p0737, p0737, p0737, p0737, p0737, p0737, p0737] t else ![p0732, p0732, p0732, p0734, p0734, p0736, p0736, p0736, p0736, p0736, p0736, p0736, p0736, p0736, p0736] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W8

end
end Riesz10S3.CellCert.WindowPoly
