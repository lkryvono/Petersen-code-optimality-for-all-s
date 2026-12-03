import RieszProof.MomentsPowers
import RieszProof.TriangleNonneg

/-! The four checked triangle certificates imply all integer-power energy
bounds, including for unit vectors with repeated labels. -/
namespace Riesz10S3.Moments

theorem powerGap_nonneg {X : Cloud} (hX : ∀ i, ‖X i‖ = 1)
    (n : ℕ) (hn : 7 ≤ n) : 0 ≤ powerGap n X :=
  powerGap_nonneg_of_triangle_residuals hX Triangle.residual_nonneg n hn

#print axioms powerGap_nonneg

end Riesz10S3.Moments
