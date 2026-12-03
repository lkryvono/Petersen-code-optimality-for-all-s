import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.QDeep.L0

namespace Riesz10S3.ScalarBivar.Regions.QDeep
open CellCert.Rect

def box : Box := ⟨(1/200), (17/10), (21/50), (33/50)⟩
def tree : Tree := .leaf
def polynomial : Bi := qCore (-21/50000) internal

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.QDeep.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact (transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.QDeep.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.QDeep
