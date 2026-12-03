import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.NarrowHigh.L0
import RieszProof.ScalarLeaves.NarrowHigh.L1
import RieszProof.ScalarLeaves.NarrowHigh.L2
import RieszProof.ScalarLeaves.NarrowHigh.L3

namespace Riesz10S3.ScalarBivar.Regions.NarrowHigh
open CellCert.Rect

def box : Box := ⟨(4/5), (17/10), (21/50), (891/200)⟩
def tree : Tree := (.y (.x (.y .leaf .leaf) .leaf) .leaf)
def polynomial : Bi := band (C 0.88)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.NarrowHigh.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.NarrowHigh.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.NarrowHigh
