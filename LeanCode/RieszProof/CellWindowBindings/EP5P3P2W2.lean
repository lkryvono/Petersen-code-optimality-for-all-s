import RieszProof.CellWindowData.G102
import RieszProof.CellWindowData.G103
import RieszProof.CellWindowData.G104
import RieszProof.CellWindowData.G105
import RieszProof.CellWindowData.G106

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W2
def row : Window := (windows .EP5P3P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1025, p1027, p1029, p1031, p1033, p1035, p1037, p1039, p1041, p1043, p1045, p1047, p1049, p1051, p1053, p1055, p1057, p1059, p1061, p1063] t else ![p1024, p1026, p1028, p1030, p1032, p1034, p1036, p1038, p1040, p1042, p1044, p1046, p1048, p1050, p1052, p1054, p1056, p1058, p1060, p1062] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3P2 row t.val u = true := by decide +kernel
end EP5P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
