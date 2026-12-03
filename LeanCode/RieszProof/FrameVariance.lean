import RieszProof.ConformalSecant
import Mathlib.Tactic

noncomputable section
namespace Riesz10S3
open Matrix Finset

private theorem frame_trace_unit {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) :
    ∑ a, frameOperator X a a = 10 := by
  change (∑ a, ∑ i, (X i).ofLp a * (X i).ofLp a) = 10
  rw [sum_comm]
  simp [← sq, ← EuclideanSpace.real_norm_sq_eq, hX]

private theorem variance_eq_frame (e : Point) (X : Cloud) :
    directionalVariance e X = ∑ a, ∑ b, frameOperator X a b * (e.ofLp a * e.ofLp b) := by
  let R : Matrix (Fin 10) (Fin 4) ℝ := Matrix.of fun i a => (X i).ofLp a
  have hc (i : Fin 10) : R.mulVec e.ofLp i = inner ℝ e (X i) := by
    simp [R, mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hQ : directionalVariance e X = dotProduct e.ofLp ((frameOperator X).mulVec e.ofLp) := by
    change _ = dotProduct e.ofLp ((Rᵀ * R).mulVec e.ofLp)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose]
    simp only [directionalVariance, dotProduct, hc, sq]
  rw [hQ]
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- A unit-direction Rayleigh quotient differs from 5/2 by at most √(3F/4). -/
theorem variance_frame_bound {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) {e : Point} (he : ‖e‖ = 1) :
    (directionalVariance e X - 5/2)^2 ≤ (3/4)*frameDefect X := by
  let v : Fin 4 → ℝ := e.ofLp
  let D := frameOperator X - (5/2:ℝ) • 1
  let U (a b : Fin 4) := v a*v b - (if a=b then 1/4 else 0)
  have hn : ∑ a, (v a)^2 = 1 := by
    change (∑ a, (e.ofLp a)^2) = 1; rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  have ht := frame_trace_unit hX
  have hu (a b) : (U a b)^2 = (v a)^2*(v b)^2 +
      (if a=b then 1/16-(v a)^2/2 else 0) := by
    by_cases hab : a=b
    · subst b; simp [U]; ring
    · simp [U,hab]; ring
  have hun : (∑ a, ∑ b, (U a b)^2) = 3/4 := by
    simp only [hu, sum_add_distrib, ← mul_sum, hn, mul_one, sum_ite_eq, mem_univ, if_true,
      sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hdu (a b) : D a b*U a b = frameOperator X a b*(v a*v b) -
      (if a=b then (5/2)*(v a)^2 + frameOperator X a a / 4 - 5/8 else 0) := by
    by_cases hab : a=b
    · subst b; simp [D,U]; ring
    · simp [D,U,hab]
  have hprod : (∑ a, ∑ b, D a b*U a b) = directionalVariance e X - 5/2 := by
    simp only [hdu, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_add_distrib,
      ← mul_sum, hn, ← sum_div, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [variance_eq_frame]
    norm_num [v]
  have hnorm : (∑ a, ∑ b, (D a b)^2) = frameDefect X := by
    rw [frameDefect_eq_sum_sq, sum_comm]
  have h := sum_mul_sq_le_sq_mul_sq (univ.sigma fun _ : Fin 4 => (univ : Finset (Fin 4)))
    (fun q => D q.1 q.2) (fun q => U q.1 q.2)
  simpa only [sum_sigma, hprod, hun, hnorm, mul_comm (3/4:ℝ) _] using h

theorem variance_bounds_of_frame {X : Cloud} (hX : ∀ i, ‖X i‖ = 1)
    (hF : frameDefect X < 0.927) {e : Point} (he : ‖e‖ = 1) :
    1.66 < directionalVariance e X ∧ directionalVariance e X < 3.34 := by
  have h := variance_frame_bound hX he
  constructor <;> nlinarith only [h, hF, sq_nonneg (directionalVariance e X-1.66),
    sq_nonneg (directionalVariance e X-3.34)]

end Riesz10S3

