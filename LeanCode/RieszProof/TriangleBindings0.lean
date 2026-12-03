import RieszProof.TriangleRow0
import RieszProof.TriangleLocalBound
import RieszProof.TriangleOuterBound

namespace Riesz10S3.Triangle
open Sparse

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The sparse polynomial for the box checker is the very same polynomial reconstructed from (P1). -/
theorem sparse_bind0 (u v w : ℝ) : value Outer.terms0 u v w = polynomial0 u v w := by
  norm_num (config := {maxSteps := 1000000}) [Outer.terms0, value, termValue, polynomial0]
  ring

/-- Translation of the original polynomial at contact 0 for row 0. -/
theorem shift_bind00 (x y z : ℝ) :
    Inner.shifted Inner.data00 x y z = 6^10 * polynomial0 (x + (-2/3)) (y + (-2/3)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data00, value, termValue, polynomial0]
  ring

/-- Translation of the original polynomial at contact 1 for row 0. -/
theorem shift_bind01 (x y z : ℝ) :
    Inner.shifted Inner.data01 x y z = 6^10 * polynomial0 (x + (-2/3)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data01, value, termValue, polynomial0]
  ring

/-- Translation of the original polynomial at contact 2 for row 0. -/
theorem shift_bind02 (x y z : ℝ) :
    Inner.shifted Inner.data02 x y z = 6^10 * polynomial0 (x + (1/6)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data02, value, termValue, polynomial0]
  ring

end Riesz10S3.Triangle
