import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.MarkedLow.L0

namespace Riesz10S3.ScalarBivar.Regions.MarkedLow
open CellCert.Rect

def box : Box := ⟨(1/200), (1/5), (891/200), (471/100)⟩
def tree : Tree := .leaf
def polynomial : Bi := ordinaryHigh lowNum lowDen

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.MarkedLow.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact (transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.MarkedLow.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.MarkedLow
