import RieszProof.CellWindowData.G006
import RieszProof.CellWindowData.G007
import RieszProof.CellWindowData.G008

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W2
def row : Window := (windows .EP5P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0061, p0063, p0065, p0067, p0069, p0071, p0073, p0075, p0077, p0079, p0081, p0083, p0085, p0087, p0089] t else ![p0060, p0062, p0064, p0066, p0068, p0070, p0072, p0074, p0076, p0078, p0080, p0082, p0084, p0086, p0088] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W2

end
end Riesz10S3.CellCert.WindowPoly
