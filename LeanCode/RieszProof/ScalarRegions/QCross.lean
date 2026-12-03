import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.QCross.L0
import RieszProof.ScalarLeaves.QCross.L1
import RieszProof.ScalarLeaves.QCross.L2
import RieszProof.ScalarLeaves.QCross.L3
import RieszProof.ScalarLeaves.QCross.L4
import RieszProof.ScalarLeaves.QCross.L5
import RieszProof.ScalarLeaves.QCross.L6
import RieszProof.ScalarLeaves.QCross.L7
import RieszProof.ScalarLeaves.QCross.L8
import RieszProof.ScalarLeaves.QCross.L9

namespace Riesz10S3.ScalarBivar.Regions.QCross
open CellCert.Rect

def box : Box := ⟨(1/200), (17/10), (99/50), (471/100)⟩
def tree : Tree := (.y (.x (.y (.x .leaf (.y (.x .leaf .leaf) .leaf)) .leaf) .leaf) (.x .leaf (.y .leaf (.x .leaf .leaf))))
def polynomial : Bi := qCore (11/200000) cross

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.QCross.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩,(transport_leaf leaf4 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf5 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf6 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf7 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf8 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf9 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.QCross.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.QCross
