import RieszProof.TriangleRow1
import RieszProof.TriangleLocalBound
import RieszProof.TriangleOuterBound

namespace Riesz10S3.Triangle
open Sparse

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The sparse polynomial for the box checker is the very same polynomial reconstructed from (P1). -/
theorem sparse_bind1 (u v w : ℝ) : value Outer.terms1 u v w = polynomial1 u v w := by
  norm_num (config := {maxSteps := 1000000}) [Outer.terms1, value, termValue, polynomial1]
  ring

/-- Translation of the original polynomial at contact 0 for row 1. -/
theorem shift_bind10 (x y z : ℝ) :
    Inner.shifted Inner.data10 x y z = 6^10 * polynomial1 (x + (-2/3)) (y + (-2/3)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data10, value, termValue, polynomial1]
  ring

/-- Translation of the original polynomial at contact 1 for row 1. -/
theorem shift_bind11 (x y z : ℝ) :
    Inner.shifted Inner.data11 x y z = 6^10 * polynomial1 (x + (-2/3)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data11, value, termValue, polynomial1]
  ring

/-- Translation of the original polynomial at contact 2 for row 1. -/
theorem shift_bind12 (x y z : ℝ) :
    Inner.shifted Inner.data12 x y z = 6^10 * polynomial1 (x + (1/6)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data12, value, termValue, polynomial1]
  ring

end Riesz10S3.Triangle
