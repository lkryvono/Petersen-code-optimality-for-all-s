import Subharmonic.Transfer
import Subharmonic.Normalization

namespace Subharmonic

/-- The Hermite contact remainder vanishes on each labeled reference edge. -/
theorem edgeZ_Q_D (e : Edge) : Resolvent.D (edgeZ Q e) = 0 := by
  have hroot : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  rcases edgeZ_Q_contact e with hp | hm | hn
  · rw [hp, Resolvent.D, show ((3+Real.sqrt 5)/8)^2-3*((3+Real.sqrt 5)/8)/4+1/16 = 0 by nlinarith]
    ring
  · rw [hm]
    norm_num [Resolvent.D]
  · rw [hn, Resolvent.D, show ((3-Real.sqrt 5)/8)^2-3*((3-Real.sqrt 5)/8)/4+1/16 = 0 by nlinarith]
    ring

#print axioms Resolvent.small_gap
#print axioms Resolvent.capped_gap
#print axioms Resolvent.capped_gap_strict
#print axioms edgeZ_Q_D

end Subharmonic
