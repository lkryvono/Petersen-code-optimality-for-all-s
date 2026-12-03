import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.QShallow.L0
import RieszProof.ScalarLeaves.QShallow.L1
import RieszProof.ScalarLeaves.QShallow.L2

namespace Riesz10S3.ScalarBivar.Regions.QShallow
open CellCert.Rect

def box : Box := ⟨(1/200), (17/10), (4563/1250), (471/100)⟩
def tree : Tree := (.y (.x .leaf .leaf) .leaf)
def polynomial : Bi := qCore (33/100000) internal

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.QShallow.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.QShallow.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.QShallow
