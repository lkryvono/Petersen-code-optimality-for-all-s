import RieszProof.SlabTriangleSum
import RieszProof.MatchingCertOrdered

namespace Riesz10S3.Slabs
open CAP.Wsos CAP.ThreePoint HarmonicRetained S3N10 N10Cert.S2

/-- S2's physical C11 certificates pay this ordered triple reserve in the exact harmonic identity. -/
theorem s2_ordered_slack {X : Cloud} (hX : IsConfiguration X) (hc : S2Cell X)
    (hcap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485) (hF : frameDefect X < 0.927) :
    6*(0.00094:ℝ) ≤ dsum3 (triangleSlack cert lab X) := by
  rw [sum_triangleSlack cert lab lab_ok X]
  exact mul_le_mul_of_nonneg_left (sorted_triangle_slack_gt hX hc hcap hF).le (by norm_num)

end Riesz10S3.Slabs
