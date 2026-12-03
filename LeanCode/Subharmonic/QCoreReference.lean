import Subharmonic.Reference
import Subharmonic.QCoreInterpolation
import S3N10.CellQ

/-! Harmonic and fourth reference energies in normalized Gram coordinates. -/
noncomputable section
namespace Subharmonic.QCore
open S3N10 hiding E4
open Finset

theorem zSum_w {X : Cloud} (hx : UnitCloud X) : zSum X w = energyE X := by
  rw [energyE_eq_pot X hx]
  simp only [zSum, Subharmonic.pairSum, filter_lt_eq_Ioi]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold z w pot; ring

theorem reference_w :
    zSum Q w = 45/2 ∧ zSum Q (fun v => (w v)^2) = 49/4 := by
  have wlo : w ((3-√5)/8) = (5-√5)/10 := by
    unfold w
    apply (div_eq_iff (by linarith [CellQ.sqrt5_gt])).2
    nlinarith only [CellQ.sqrt5_sq]
  have whi : w ((3+√5)/8) = (5+√5)/10 := by
    unfold w
    apply (div_eq_iff (by linarith [CellQ.sqrt5_lt])).2
    nlinarith only [CellQ.sqrt5_sq]
  rw [zSum_Q, zSum_Q]
  simp only [wlo, whi, show w (1/2) = 1/2 by norm_num [w]]
  constructor <;> nlinarith only [CellQ.sqrt5_sq]

end Subharmonic.QCore
