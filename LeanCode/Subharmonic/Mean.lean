import Subharmonic.Reference
import Subharmonic.OrdinaryPolynomial

/-! Identification of the rational reference means used by the ordinary-cell
certificates with moments of the actual ten-point cloud. -/
namespace Subharmonic.Ordinary
open Real

private theorem root_recurrence (u : ℝ) (hu : u^2 = 6*u-4) (k : ℕ) :
    u^(k+2) = 6*u^(k+1)-4*u^k := by
  rw [pow_add, hu, pow_succ]
  ring

theorem contactPowers_spec (k : ℕ) :
    ((contactPowers k).1 : ℝ) = (3+√5)^k + (3-√5)^k ∧
    ((contactPowers k).2 : ℝ) = (3+√5)^(k+1) + (3-√5)^(k+1) := by
  induction k with
  | zero => norm_num [contactPowers]
  | succ k ih =>
    have hp : (3+√5)^2 = 6*(3+√5)-4 := by nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
    have hm : (3-√5)^2 = 6*(3-√5)-4 := by nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
    refine ⟨ih.2, ?_⟩
    change (((6*(contactPowers k).2-4*(contactPowers k).1 : ℤ) : ℝ)) = _
    push_cast
    rw [ih.1, ih.2, root_recurrence _ hp, root_recurrence _ hm]
    ring

theorem refMean_eq (k : ℕ) : (refMean k : ℝ) = zSum Q (fun v => v^k)/45 := by
  rw [zSum_Q, refMean]
  push_cast
  rw [(contactPowers_spec k).1]
  simp only [div_pow, one_pow]
  have h (k : ℕ) : (8:ℝ)^k = 4^k*2^k := by rw [← mul_pow]; norm_num
  rw [h]
  field_simp
  ring

end Subharmonic.Ordinary
