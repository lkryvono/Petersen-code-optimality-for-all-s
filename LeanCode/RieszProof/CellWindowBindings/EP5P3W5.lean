import RieszProof.CellWindowData.G093
import RieszProof.CellWindowData.G094

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W5
def row : Window := (windows .EP5P3)[5]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0939, p0939, p0939, p0941, p0941, p0941, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943, p0943] t else ![p0938, p0938, p0938, p0940, p0940, p0940, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942, p0942] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W5

end
end Riesz10S3.CellCert.WindowPoly
