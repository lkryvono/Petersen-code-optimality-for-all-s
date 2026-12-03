import RieszProof.CellWindowData.G000
import RieszProof.CellWindowData.G001
import RieszProof.CellWindowData.G002

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W0
def row : Window := (windows .EP5P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0001, p0003, p0005, p0007, p0009, p0011, p0013, p0015, p0017, p0019, p0021, p0023, p0025, p0027, p0029] t else ![p0000, p0002, p0004, p0006, p0008, p0010, p0012, p0014, p0016, p0018, p0020, p0022, p0024, p0026, p0028] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W0

end
end Riesz10S3.CellCert.WindowPoly
