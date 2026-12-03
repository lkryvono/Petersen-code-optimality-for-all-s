import RieszProof.ScalarCertRegions
import RieszProof.ScalarCertFastAssembly
import RieszProof.ScalarLeaves.OrdinaryHigh.L0
import RieszProof.ScalarLeaves.OrdinaryHigh.L1
import RieszProof.ScalarLeaves.OrdinaryHigh.L2
import RieszProof.ScalarLeaves.OrdinaryHigh.L3
import RieszProof.ScalarLeaves.OrdinaryHigh.L4
import RieszProof.ScalarLeaves.OrdinaryHigh.L5
import RieszProof.ScalarLeaves.OrdinaryHigh.L6
import RieszProof.ScalarLeaves.OrdinaryHigh.L7
import RieszProof.ScalarLeaves.OrdinaryHigh.L8
import RieszProof.ScalarLeaves.OrdinaryHigh.L9
import RieszProof.ScalarLeaves.OrdinaryHigh.L10
import RieszProof.ScalarLeaves.OrdinaryHigh.L11
import RieszProof.ScalarLeaves.OrdinaryHigh.L12
import RieszProof.ScalarLeaves.OrdinaryHigh.L13
import RieszProof.ScalarLeaves.OrdinaryHigh.L14
import RieszProof.ScalarLeaves.OrdinaryHigh.L15
import RieszProof.ScalarLeaves.OrdinaryHigh.L16
import RieszProof.ScalarLeaves.OrdinaryHigh.L17
import RieszProof.ScalarLeaves.OrdinaryHigh.L18
import RieszProof.ScalarLeaves.OrdinaryHigh.L19
import RieszProof.ScalarLeaves.OrdinaryHigh.L20
import RieszProof.ScalarLeaves.OrdinaryHigh.L21
import RieszProof.ScalarLeaves.OrdinaryHigh.L22
import RieszProof.ScalarLeaves.OrdinaryHigh.L23
import RieszProof.ScalarLeaves.OrdinaryHigh.L24
import RieszProof.ScalarLeaves.OrdinaryHigh.L25
import RieszProof.ScalarLeaves.OrdinaryHigh.L26
import RieszProof.ScalarLeaves.OrdinaryHigh.L27
import RieszProof.ScalarLeaves.OrdinaryHigh.L28
import RieszProof.ScalarLeaves.OrdinaryHigh.L29
import RieszProof.ScalarLeaves.OrdinaryHigh.L30
import RieszProof.ScalarLeaves.OrdinaryHigh.L31
import RieszProof.ScalarLeaves.OrdinaryHigh.L32
import RieszProof.ScalarLeaves.OrdinaryHigh.L33
import RieszProof.ScalarLeaves.OrdinaryHigh.L34
import RieszProof.ScalarLeaves.OrdinaryHigh.L35
import RieszProof.ScalarLeaves.OrdinaryHigh.L36
import RieszProof.ScalarLeaves.OrdinaryHigh.L37
import RieszProof.ScalarLeaves.OrdinaryHigh.L38
import RieszProof.ScalarLeaves.OrdinaryHigh.L39
import RieszProof.ScalarLeaves.OrdinaryHigh.L40
import RieszProof.ScalarLeaves.OrdinaryHigh.L41
import RieszProof.ScalarLeaves.OrdinaryHigh.L42
import RieszProof.ScalarLeaves.OrdinaryHigh.L43
import RieszProof.ScalarLeaves.OrdinaryHigh.L44
import RieszProof.ScalarLeaves.OrdinaryHigh.L45
import RieszProof.ScalarLeaves.OrdinaryHigh.L46
import RieszProof.ScalarLeaves.OrdinaryHigh.L47
import RieszProof.ScalarLeaves.OrdinaryHigh.L48
import RieszProof.ScalarLeaves.OrdinaryHigh.L49
import RieszProof.ScalarLeaves.OrdinaryHigh.L50

namespace Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
open CellCert.Rect

def box : Box := ⟨(1/5), (17/10), (21/50), (471/100)⟩
def tree : Tree := (.y (.x (.y (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf))) .leaf) (.y (.x (.y .leaf (.x .leaf .leaf)) .leaf) (.x (.y (.x .leaf .leaf) (.x .leaf (.y .leaf (.x .leaf .leaf)))) .leaf))) (.x .leaf (.y (.x (.y (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf))) (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf)))) .leaf) (.x (.y (.x .leaf (.y (.x .leaf (.y .leaf (.x .leaf .leaf))) (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf))))) (.x .leaf (.y (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf))) (.x .leaf (.y (.x .leaf .leaf) (.x .leaf .leaf)))))) .leaf))))
def polynomial : Bi := ordinary (C 0.00065) (C 1)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : CellCert.FastRect.check IntRegions.OrdinaryHigh.data box tree = true := by
  simp only [tree, CellCert.FastRect.check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨(transport_leaf leaf0 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf1 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf2 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf3 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf4 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,(transport_leaf leaf5 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf6 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf7 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf8 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩,(transport_leaf leaf9 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf10 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf11 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf12 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf13 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf14 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf15 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩,(transport_leaf leaf16 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf17 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨⟨⟨(transport_leaf leaf18 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf19 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf20 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf21 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf22 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf23 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf24 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf25 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf26 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf27 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩,(transport_leaf leaf28 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨⟨⟨(transport_leaf leaf29 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf30 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf31 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨(transport_leaf leaf32 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf33 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf34 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf35 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf36 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf37 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf38 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩⟩,⟨(transport_leaf leaf39 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf40 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf41 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf42 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf43 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf44 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩,⟨(transport_leaf leaf45 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),⟨⟨(transport_leaf leaf46 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf47 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩,⟨(transport_leaf leaf48 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box])),(transport_leaf leaf49 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩⟩⟩,(transport_leaf leaf50 (by norm_num [box]) (by norm_num [box]) (by norm_num [box]) (by norm_num [box]))⟩⟩⟩⟩

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval polynomial y x := by
  exact IntRegions.OrdinaryHigh.positive_of_data (CellCert.FastRect.check_sound tree checked hyl hyh hxl hxh)

end Riesz10S3.ScalarBivar.Regions.OrdinaryHigh
