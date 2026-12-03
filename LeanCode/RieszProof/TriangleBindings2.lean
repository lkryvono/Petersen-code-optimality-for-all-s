import RieszProof.TriangleRow2
import RieszProof.TriangleLocalBound
import RieszProof.TriangleOuterBound

namespace Riesz10S3.Triangle
open Sparse

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The sparse polynomial for the box checker is the very same polynomial reconstructed from (P1). -/
theorem sparse_bind2 (u v w : ℝ) : value Outer.terms2 u v w = polynomial2 u v w := by
  norm_num (config := {maxSteps := 1000000}) [Outer.terms2, value, termValue, polynomial2]
  ring

/-- Translation of the original polynomial at contact 0 for row 2. -/
theorem shift_bind20 (x y z : ℝ) :
    Inner.shifted Inner.data20 x y z = 6^10 * polynomial2 (x + (-2/3)) (y + (-2/3)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data20, value, termValue, polynomial2]
  ring

/-- Translation of the original polynomial at contact 1 for row 2. -/
theorem shift_bind21 (x y z : ℝ) :
    Inner.shifted Inner.data21 x y z = 6^10 * polynomial2 (x + (-2/3)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data21, value, termValue, polynomial2]
  ring

/-- Translation of the original polynomial at contact 2 for row 2. -/
theorem shift_bind22 (x y z : ℝ) :
    Inner.shifted Inner.data22 x y z = 6^10 * polynomial2 (x + (1/6)) (y + (1/6)) (z + (1/6)) := by
  norm_num (config := {maxSteps := 1000000}) [Inner.shifted, Inner.quad, Inner.data22, value, termValue, polynomial2]
  ring

end Riesz10S3.Triangle
