import RieszProof.ScalarCorePricesBridge
import RieszProof.ScalarRegions.PCore
import RieszProof.ScalarRegions.QDeep
import RieszProof.ScalarRegions.QShallow
import RieszProof.ScalarRegions.QCross

namespace Riesz10S3.ScalarBivar
/-- The four actual C6 core prices on the complete middle interval. -/
theorem corePrices {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) : Middle.CorePrices y := by
  apply core_prices_of_tests hy hy'
  · intro yy xx yl yh xl xh
    have h := Regions.PCore.positive (y := yy) (x := xx) (by norm_num [Regions.PCore.box]; linarith) (by norm_num [Regions.PCore.box]; linarith)
      (by norm_num [Regions.PCore.box]; linarith) (by norm_num [Regions.PCore.box]; linarith)
    simpa [Regions.PCore.polynomial] using h
  · intro yy xx yl yh xl xh
    have h := Regions.QDeep.positive (y := yy) (x := xx) (by norm_num [Regions.QDeep.box]; linarith) (by norm_num [Regions.QDeep.box]; linarith)
      (by norm_num [Regions.QDeep.box]; linarith) (by norm_num [Regions.QDeep.box]; linarith)
    rw [show (-0.00042 : ℚ) = -21/50000 by norm_num]
    exact h
  · intro yy xx yl yh xl xh
    have h := Regions.QShallow.positive (y := yy) (x := xx) (by norm_num [Regions.QShallow.box]; linarith) (by norm_num [Regions.QShallow.box]; linarith)
      (by norm_num [Regions.QShallow.box]; linarith) (by norm_num [Regions.QShallow.box]; linarith)
    rw [show (0.00033 : ℚ) = 33/100000 by norm_num]
    exact h
  · intro yy xx yl yh xl xh
    have h := Regions.QCross.positive (y := yy) (x := xx) (by norm_num [Regions.QCross.box]; linarith) (by norm_num [Regions.QCross.box]; linarith)
      (by norm_num [Regions.QCross.box]; linarith) (by norm_num [Regions.QCross.box]; linarith)
    rw [show (0.000055 : ℚ) = 11/200000 by norm_num]
    exact h

end Riesz10S3.ScalarBivar
