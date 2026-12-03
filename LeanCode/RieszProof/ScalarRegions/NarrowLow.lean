import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.NarrowLow.L0
import RieszProof.ScalarLeaves.NarrowLow.L1
import RieszProof.ScalarLeaves.NarrowLow.L2
import RieszProof.ScalarLeaves.NarrowLow.L3
import RieszProof.ScalarLeaves.NarrowLow.L4
import RieszProof.ScalarLeaves.NarrowLow.L5
import RieszProof.ScalarLeaves.NarrowLow.L6
import RieszProof.ScalarLeaves.NarrowLow.L7
import RieszProof.ScalarLeaves.NarrowLow.L8

namespace Riesz10S3.ScalarBivar.Regions.NarrowLow
open CellCert.Rect

def box : Box := ⟨(1/200), (4/5), (21/50), (891/200)⟩
def tree : Tree := (.y (.x (.y (.x .leaf .leaf) (.x .leaf .leaf)) .leaf) (.x (.y (.x .leaf .leaf) .leaf) .leaf))
def polynomial : Bi := band thetaLow

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.NarrowLow.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩,(transport_leaf leaf4 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf5 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf6 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf7 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,(transport_leaf leaf8 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.NarrowLow.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.NarrowLow
