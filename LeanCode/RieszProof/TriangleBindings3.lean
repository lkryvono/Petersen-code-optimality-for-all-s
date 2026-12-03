import RieszProof.TriangleRow3
import RieszProof.TriangleLocalBound
import RieszProof.TriangleOuterBound

namespace Riesz10S3.Triangle
open Sparse

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The sparse polynomial for the box checker is the very same polynomial reconstructed from (P1). -/
theorem sparse_bind3 (u v w : ℝ) : value Outer.terms3 u v w = polynomial3 u v w := by
  norm_num (config := {maxSteps := 1000000}) [Outer.terms3, value, termValue, polynomial3]
  ring

/-- Translation of the original polynomial at contact 0 for row 3. -/
theorem shift_bind30 (x y z : ℝ) :
    Inner.shifted Inner.data30 x y z = 6^10 * polynomial3 (x + (-2/3)) (y + (-2/3)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data30, value, termValue, polynomial3]
  ring

/-- Translation of the original polynomial at contact 1 for row 3. -/
theorem shift_bind31 (x y z : ℝ) :
    Inner.shifted Inner.data31 x y z = 6^10 * polynomial3 (x + (-2/3)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data31, value, termValue, polynomial3]
  ring

/-- Translation of the original polynomial at contact 2 for row 3. -/
theorem shift_bind32 (x y z : ℝ) :
    Inner.shifted Inner.data32 x y z = 6^10 * polynomial3 (x + (1/6)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data32, value, termValue, polynomial3]
  ring

end Riesz10S3.Triangle
