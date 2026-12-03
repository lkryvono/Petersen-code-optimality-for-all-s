import RieszProof.Conformal
import RieszProof.Endpoint
import RieszProof.Moments

noncomputable section
namespace Riesz10S3

/-- The harmonic lower bound applied to every boost gives a quadratic on (-1,1). -/
theorem harmonic_boost_quadratic {e : Point} (he : ‖e‖ = 1) {X : Cloud}
    (hX : IsConfiguration X) {b : ℝ} (hb : |b| < 1) :
    0 ≤ (energy 2 X - 45/2) + b * directionalForce 1 e X + (45/2 + boostCross e X)*b^2 := by
  have h := (harmonic_endpoint.2.2.2 _ (boost_configuration hb he hX)).1
  have hbnd : 45 / 2 ≤ directionalEnergy 1 e X b := by
    exact h.trans_eq (by simpa only [mul_one] using boost_energy hb he hX 1)
  have hp := boost_one_sub_sq_pos hb
  nlinarith only [mul_le_mul_of_nonneg_left hbnd hp.le, harmonic_boost_expansion hb e X]

theorem harmonic_boost_discriminant {e : Point} (he : ‖e‖ = 1) {X : Cloud}
    (hX : IsConfiguration X) (ha : 0 < 45/2 + boostCross e X)
    (hsmall : energy 2 X - 45/2 < 45/2 + boostCross e X) :
    (directionalForce 1 e X)^2 ≤ 4*(45/2 + boostCross e X)*(energy 2 X - 45/2) :=
  Moments.boostDiscriminant ha hsmall fun _ hb => harmonic_boost_quadratic he hX (abs_lt.mpr hb)

end Riesz10S3

