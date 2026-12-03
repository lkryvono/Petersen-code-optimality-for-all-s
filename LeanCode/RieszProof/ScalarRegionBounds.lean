import RieszProof.ScalarCorePricesBridge
import RieszProof.ScalarRegions.OrdinaryLow
import RieszProof.ScalarRegions.OrdinaryHigh
import RieszProof.ScalarRegions.MarkedLow
import RieszProof.ScalarRegions.MarkedHigh
import RieszProof.ScalarRegions.LowerMoment
import RieszProof.ScalarRegions.FullBand
import RieszProof.ScalarRegions.NarrowLow
import RieszProof.ScalarRegions.NarrowHigh
import RieszProof.ScalarRegions.S2Low
import RieszProof.ScalarRegions.S2High

namespace Riesz10S3.ScalarBivar.Bindings
theorem ordinaryLow : PositiveOn (ordinary lowNum lowDen) 0.005 0.2 0.42 4.71 := by
  intro y x yl yh xl xh
  exact Regions.OrdinaryLow.positive (by norm_num [Regions.OrdinaryLow.box]; linarith) (by norm_num [Regions.OrdinaryLow.box]; linarith)
    (by norm_num [Regions.OrdinaryLow.box]; linarith) (by norm_num [Regions.OrdinaryLow.box]; linarith)

theorem ordinaryHigh : PositiveOn (ordinary (C 0.00065) (C 1)) 0.2 1.7 0.42 4.71 := by
  intro y x yl yh xl xh
  exact Regions.OrdinaryHigh.positive (by norm_num [Regions.OrdinaryHigh.box]; linarith) (by norm_num [Regions.OrdinaryHigh.box]; linarith)
    (by norm_num [Regions.OrdinaryHigh.box]; linarith) (by norm_num [Regions.OrdinaryHigh.box]; linarith)

theorem markedLow : PositiveOn (Riesz10S3.ScalarBivar.ordinaryHigh lowNum lowDen) 0.005 0.2 4.455 4.71 := by
  intro y x yl yh xl xh
  exact Regions.MarkedLow.positive (by norm_num [Regions.MarkedLow.box]; linarith) (by norm_num [Regions.MarkedLow.box]; linarith)
    (by norm_num [Regions.MarkedLow.box]; linarith) (by norm_num [Regions.MarkedLow.box]; linarith)

theorem markedHigh : PositiveOn (Riesz10S3.ScalarBivar.ordinaryHigh (C 0.00065) (C 1)) 0.2 1.7 4.455 4.71 := by
  intro y x yl yh xl xh
  exact Regions.MarkedHigh.positive (by norm_num [Regions.MarkedHigh.box]; linarith) (by norm_num [Regions.MarkedHigh.box]; linarith)
    (by norm_num [Regions.MarkedHigh.box]; linarith) (by norm_num [Regions.MarkedHigh.box]; linarith)

theorem moment : PositiveOn (lowerMoment) 0.005 0.18 0 4.71 := by
  intro y x yl yh xl xh
  exact Regions.LowerMoment.positive (by norm_num [Regions.LowerMoment.box]; linarith) (by norm_num [Regions.LowerMoment.box]; linarith)
    (by norm_num [Regions.LowerMoment.box]; linarith) (by norm_num [Regions.LowerMoment.box]; linarith)

theorem full : PositiveOn (band thetaLow) 0.005 0.18 0 4.71 := by
  intro y x yl yh xl xh
  exact Regions.FullBand.positive (by norm_num [Regions.FullBand.box]; linarith) (by norm_num [Regions.FullBand.box]; linarith)
    (by norm_num [Regions.FullBand.box]; linarith) (by norm_num [Regions.FullBand.box]; linarith)

theorem narrowLo : PositiveOn (band thetaLow) 0.005 0.8 0.42 4.455 := by
  intro y x yl yh xl xh
  exact Regions.NarrowLow.positive (by norm_num [Regions.NarrowLow.box]; linarith) (by norm_num [Regions.NarrowLow.box]; linarith)
    (by norm_num [Regions.NarrowLow.box]; linarith) (by norm_num [Regions.NarrowLow.box]; linarith)

theorem narrowHi : PositiveOn (band (C 0.88)) 0.8 1.7 0.42 4.455 := by
  intro y x yl yh xl xh
  exact Regions.NarrowHigh.positive (by norm_num [Regions.NarrowHigh.box]; linarith) (by norm_num [Regions.NarrowHigh.box]; linarith)
    (by norm_num [Regions.NarrowHigh.box]; linarith) (by norm_num [Regions.NarrowHigh.box]; linarith)

theorem s2Lo : PositiveOn (band thetaSlope) 0.005 (5/7) 0 4.71 := by
  intro y x yl yh xl xh
  exact Regions.S2Low.positive (by norm_num [Regions.S2Low.box]; linarith) (by norm_num [Regions.S2Low.box]; linarith)
    (by norm_num [Regions.S2Low.box]; linarith) (by norm_num [Regions.S2Low.box]; linarith)

theorem s2Hi : PositiveOn (band (C 1)) (5/7) 1.7 0 4.71 := by
  intro y x yl yh xl xh
  exact Regions.S2High.positive (by norm_num [Regions.S2High.box]; linarith) (by norm_num [Regions.S2High.box]; linarith)
    (by norm_num [Regions.S2High.box]; linarith) (by norm_num [Regions.S2High.box]; linarith)

end Riesz10S3.ScalarBivar.Bindings
