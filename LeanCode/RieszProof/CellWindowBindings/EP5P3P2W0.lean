import RieszProof.CellWindowData.G094
import RieszProof.CellWindowData.G095
import RieszProof.CellWindowData.G096
import RieszProof.CellWindowData.G097
import RieszProof.CellWindowData.G098

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W0
def row : Window := (windows .EP5P3P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p0945, p0947, p0949, p0951, p0953, p0955, p0957, p0959, p0961, p0963, p0965, p0967, p0969, p0971, p0973, p0975, p0977, p0979, p0981, p0983] t else ![p0944, p0946, p0948, p0950, p0952, p0954, p0956, p0958, p0960, p0962, p0964, p0966, p0968, p0970, p0972, p0974, p0976, p0978, p0980, p0982] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3P2 row t.val u = true := by decide +kernel
end EP5P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
