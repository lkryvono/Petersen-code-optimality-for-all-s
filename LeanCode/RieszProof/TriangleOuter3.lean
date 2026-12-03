import RieszProof.TriangleOuterData

namespace Riesz10S3.Triangle.Outer
open N14.Box

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel check of every leaf in the eight octants for this row. -/
theorem row3_verified : ∀ i j k : Fin 2, cellOk (run 3) (cell 3 i j k) = true := by
  decide +kernel

end Riesz10S3.Triangle.Outer
