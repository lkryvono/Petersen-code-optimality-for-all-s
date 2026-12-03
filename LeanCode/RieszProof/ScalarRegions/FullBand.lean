import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.FullBand.L0
import RieszProof.ScalarLeaves.FullBand.L1
import RieszProof.ScalarLeaves.FullBand.L2
import RieszProof.ScalarLeaves.FullBand.L3
import RieszProof.ScalarLeaves.FullBand.L4
import RieszProof.ScalarLeaves.FullBand.L5
import RieszProof.ScalarLeaves.FullBand.L6

namespace Riesz10S3.ScalarBivar.Regions.FullBand
open CellCert.Rect

def box : Box := ⟨(1/200), (9/50), (0/1), (471/100)⟩
def tree : Tree := (.y (.x .leaf .leaf) (.x (.y (.x .leaf .leaf) (.x .leaf .leaf)) .leaf))
def polynomial : Bi := band thetaLow

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.FullBand.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf4 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf5 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩,(transport_leaf leaf6 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.FullBand.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.FullBand
