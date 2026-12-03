import RieszProof.CellWindowData.G098
import RieszProof.CellWindowData.G099
import RieszProof.CellWindowData.G100
import RieszProof.CellWindowData.G101
import RieszProof.CellWindowData.G102

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W1
def row : Window := (windows .EP5P3P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p0985, p0987, p0989, p0991, p0993, p0995, p0997, p0999, p1001, p1003, p1005, p1007, p1009, p1011, p1013, p1015, p1017, p1019, p1021, p1023] t else ![p0984, p0986, p0988, p0990, p0992, p0994, p0996, p0998, p1000, p1002, p1004, p1006, p1008, p1010, p1012, p1014, p1016, p1018, p1020, p1022] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3P2 row t.val u = true := by decide +kernel
end EP5P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
