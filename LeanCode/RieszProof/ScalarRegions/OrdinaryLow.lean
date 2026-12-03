import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.OrdinaryLow.L0
import RieszProof.ScalarLeaves.OrdinaryLow.L1
import RieszProof.ScalarLeaves.OrdinaryLow.L2
import RieszProof.ScalarLeaves.OrdinaryLow.L3
import RieszProof.ScalarLeaves.OrdinaryLow.L4
import RieszProof.ScalarLeaves.OrdinaryLow.L5
import RieszProof.ScalarLeaves.OrdinaryLow.L6
import RieszProof.ScalarLeaves.OrdinaryLow.L7
import RieszProof.ScalarLeaves.OrdinaryLow.L8
import RieszProof.ScalarLeaves.OrdinaryLow.L9
import RieszProof.ScalarLeaves.OrdinaryLow.L10
import RieszProof.ScalarLeaves.OrdinaryLow.L11
import RieszProof.ScalarLeaves.OrdinaryLow.L12
import RieszProof.ScalarLeaves.OrdinaryLow.L13
import RieszProof.ScalarLeaves.OrdinaryLow.L14
import RieszProof.ScalarLeaves.OrdinaryLow.L15
import RieszProof.ScalarLeaves.OrdinaryLow.L16
import RieszProof.ScalarLeaves.OrdinaryLow.L17
import RieszProof.ScalarLeaves.OrdinaryLow.L18
import RieszProof.ScalarLeaves.OrdinaryLow.L19
import RieszProof.ScalarLeaves.OrdinaryLow.L20

namespace Riesz10S3.ScalarBivar.Regions.OrdinaryLow
open CellCert.Rect

def box : Box := ⟨(1/200), (1/5), (21/50), (471/100)⟩
def tree : Tree := (.y (.x (.y (.x .leaf (.y .leaf (.x .leaf .leaf))) (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf)))) .leaf) (.x (.y (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf))) (.x .leaf .leaf)) (.y (.x .leaf .leaf) (.x .leaf .leaf))))
def polynomial : Bi := ordinary lowNum lowDen

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.OrdinaryLow.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf4 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf5 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf6 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf7 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf8 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩,(transport_leaf leaf9 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf10 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf11 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf12 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf13 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf14 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf15 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf16 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩,⟨⟨(transport_leaf leaf17 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf18 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf19 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf20 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.OrdinaryLow.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.OrdinaryLow
