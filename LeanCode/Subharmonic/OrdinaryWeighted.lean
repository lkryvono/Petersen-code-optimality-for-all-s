import Subharmonic.OrdinaryReference
import Subharmonic.Moments

/-! The finite-sum step of the ordinary-cell comparison in Section 4. -/

noncomputable section
namespace Subharmonic.Ordinary
open Finset

private theorem zSum_linear (X : Cloud) (n : ℕ) (u : ℕ → ℝ) (f : ℕ → ℝ → ℝ) :
    zSum X (fun v => ∑ j ∈ range n, u j * f j v) = ∑ j ∈ range n, u j * zSum X (f j) := by
  induction n with
  | zero => simp [zSum, pairSum]
  | succ n ih =>
    simpa only [sum_range_succ, zSum, pairSum, sum_add_distrib, ← mul_sum] using
      congrArg (· + u n * zSum X (f n)) ih

private theorem objective_sum (X : Cloud) (i : ℕ) :
    zSum X (value (objective i)) = (∑ j ∈ range 47, (control i (j+1) : ℝ) *
      delta X (fun v => v^(j+1))) - 45*(tailAllowance : ℝ) := by
  have centered (k : ℕ) : zSum X (fun v => v^k - (refMean k : ℝ)) = delta X (fun v => v^k) := by
    rw [delta, reference_moment]
    simp only [zSum, pairSum, sum_sub_distrib]
    rw [show (∑ i : Fin 10, ∑ _ ∈ Ioi i, (refMean k : ℝ)) = _ from pairSum_constant _]
  have h := zSum_linear X 47 (fun j => (control i (j+1) : ℝ)) (fun j v => v^(j+1) - (refMean (j+1) : ℝ))
  simp only [centered] at h
  simpa only [zSum, pairSum, objective_expand, sum_sub_distrib,
    show (∑ i : Fin 10, ∑ _ ∈ Ioi i, (tailAllowance : ℝ)) = _ from pairSum_constant _] using
      congrArg (· - 45*(tailAllowance : ℝ)) h

/-- A convex combination of the strict mode inequalities is strict, including
at an endpoint where only one of the weights is positive. -/
theorem weighted_strict {X : Cloud} (W c : ℕ → ℝ)
    (hw : ∀ i ∈ range 46, 0 ≤ W i) (hone : ∑ i ∈ range 46, W i = 1)
    (hc : ∀ n < 46, ∑ i ∈ range 46, W i * (control i (n+2) : ℝ) = c n)
    (hm : ∀ i : Fin 46, 0 < zSum X (value (objective i))) :
    45*(tailAllowance : ℝ) < delta X (fun v => v + ∑ n ∈ range 46, c n * v^(n+2)) := by
  let m (j : ℕ) := delta X (fun v => v^j)
  have hpos : 0 < ∑ i ∈ range 46, W i * zSum X (value (objective i)) :=
    let ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg hw).mp (hone.trans_gt zero_lt_one)
    sum_pos' (fun i hi => mul_nonneg (hw i hi) (hm ⟨i,mem_range.mp hi⟩).le)
      ⟨i,hi,mul_pos hp (hm ⟨i,mem_range.mp hi⟩)⟩
  have hlin (Y : Cloud) : zSum Y (fun v => v + ∑ n ∈ range 46, c n * v^(n+2)) =
      zSum Y (fun v => v) + ∑ n ∈ range 46, c n * zSum Y (fun v => v^(n+2)) := by
    simpa only [zSum, pairSum, sum_add_distrib] using
      congrArg (zSum Y (fun v => v) + ·) (zSum_linear Y 46 c (fun n v => v^(n+2)))
  have hcoef (j : ℕ) (hj : j < 46) :
      ∑ i ∈ range 46, W i * ((control i (j+2) : ℝ)*m (j+2)) = c j * m (j+2) := by
    simp only [← mul_assoc, ← sum_mul, hc j hj]
  have hmix : (∑ i ∈ range 46, W i * (∑ j ∈ range 47, (control i (j+1) : ℝ)*m (j+1))) =
      m 1 + ∑ j ∈ range 46, c j * m (j+2) := by
    simp only [mul_sum]
    rw [sum_comm, sum_range_succ']
    simp only [Nat.zero_add, show ∀ i, control i 1 = 1 from fun _ => rfl, Rat.cast_one, one_mul,
      ← sum_mul, hone]
    rw [sum_congr rfl fun j hj => hcoef j (mem_range.mp hj), add_comm]
  simp only [objective_sum, mul_sub, sum_sub_distrib, ← sum_mul, hone, one_mul] at hpos
  rw [show (∑ i ∈ range 46, W i * (∑ j ∈ range 47, (control i (j+1) : ℝ)*m (j+1))) = _ from hmix] at hpos
  simp only [delta, hlin, mul_sub, sum_sub_distrib, m, pow_one] at hpos ⊢
  linarith only [hpos]

end Subharmonic.Ordinary
