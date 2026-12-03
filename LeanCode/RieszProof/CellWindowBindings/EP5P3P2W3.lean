import RieszProof.CellWindowData.G106

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W3
def row : Window := (windows .EP5P3P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1065, p1065, p1065, p1065, p1067, p1067, p1067, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069, p1069] t else ![p1064, p1064, p1064, p1064, p1066, p1066, p1066, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068, p1068] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3P2 row t.val u = true := by decide +kernel
end EP5P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
