import RieszProof.SlabCaps
import RieszProof.CellSlabRegions.S2AllSmall
import RieszProof.CellSlabRegions.S2HighSmall
import RieszProof.CellSlabRegions.S2HighLarge

noncomputable section
namespace Riesz10S3.Slabs
open ScalarBivar CellCert.SlabRects

theorem s2SmallDebitTest {y x : ℝ} (yl : 0.14 ≤ y) (yh : y ≤ 0.30) (xl : 0.30 ≤ x) (xh : x ≤ 4.71) :
    0 < eval s2AllSmall y x := S2AllSmall.positive
  (by norm_num [S2AllSmall.box] at *; exact yl) (by norm_num [S2AllSmall.box] at *; exact yh)
  (by norm_num [S2AllSmall.box] at *; exact xl) (by norm_num [S2AllSmall.box] at *; exact xh)

theorem s2SmallCreditTest {y x : ℝ} (yl : 0.14 ≤ y) (yh : y ≤ 0.30) (xl : 4.455 ≤ x) (xh : x ≤ 4.71) :
    0 < eval s2HighSmall y x := S2HighSmall.positive
  (by norm_num [S2HighSmall.box] at *; exact yl) (by norm_num [S2HighSmall.box] at *; exact yh)
  (by norm_num [S2HighSmall.box] at *; exact xl) (by norm_num [S2HighSmall.box] at *; exact xh)

theorem s2LargeCreditTest {y x : ℝ} (yl : 0.30 ≤ y) (yh : y ≤ 1.7) (xl : 4.455 ≤ x) (xh : x ≤ 4.71) :
    0 < eval s2HighLarge y x := S2HighLarge.positive
  (by norm_num [S2HighLarge.box] at *; exact yl) (by norm_num [S2HighLarge.box] at *; exact yh)
  (by norm_num [S2HighLarge.box] at *; exact xl) (by norm_num [S2HighLarge.box] at *; exact xh)

theorem s2_small_debit_verified {y x : ℝ} (hy : 0.14 ≤ y) (hu : y ≤ 0.30)
    (hx : 0.30 ≤ x) (hx' : x ≤ 4.71) : -0.004*y*(innerDot x)^2 < normalized y x :=
  s2_small_debit hy hu hx hx' (s2SmallDebitTest hy hu hx hx')

theorem s2_small_credit_verified {y x : ℝ} (hy : 0.14 ≤ y) (hu : y ≤ 0.30)
    (hx : 4.455 ≤ x) (hx' : x ≤ 4.71) : 0.033*y < normalized y x :=
  s2_small_credit hy hu hx hx' (s2SmallCreditTest hy hu hx hx')

theorem s2_large_credit_verified {y x : ℝ} (hy : 0.30 ≤ y) (hu : y ≤ 1.7)
    (hx : 4.455 ≤ x) (hx' : x ≤ 4.71) : 0.0122 < normalized y x :=
  s2_large_credit hy hu hx hx' (s2LargeCreditTest hy hu hx hx')

end Riesz10S3.Slabs

