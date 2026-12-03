import RieszProof.Geometry
import RieszProof.Reference

noncomputable section
namespace Riesz10S3
open Real Matrix

/-- The angles in the second pentagon differ from the harmonic coordinates by exactly (2π). -/
theorem coords_Q : (fun i => (Q i).ofLp) = S3N10.Qstar := by
  funext n
  dsimp only [Q, S3N10.Qstar]
  by_cases h : (n : ℕ) < 5
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have hc : 2 * π * ((n : ℕ) : ℝ) / 5 = 2 * π * ((n.val - 5 : ℕ) : ℝ) / 5 + 2 * π := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc, cos_add_two_pi, sin_add_two_pi]

private theorem sum_zero_from_coordinates (X : Cloud) (Y : Fin 10 → Fin 4 → ℝ)
    (hc : (fun i => (X i).ofLp) = Y) (h : ∀ k, ∑ i, Y i k = 0) : ∑ i, X i = 0 := by
  subst Y
  apply WithLp.ofLp_injective 2
  funext k
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] using h k

theorem sum_P_eq_zero : ∑ i, P i = 0 := by
  apply sum_zero_from_coordinates P _ coords_P
  intro k
  fin_cases k <;> simp [S3N10.Pstar, Fin.sum_univ_succ] <;> ring

theorem sum_Q_eq_zero : ∑ i, Q i = 0 := by
  apply sum_zero_from_coordinates Q _ coords_Q
  intro k
  rw [S3N10.Qstar_eq_pentagons, S3N10.cos_two_pi_div_five, S3N10.cos_four_pi_div_five]
  fin_cases k <;> simp [S3N10.pentagons, Fin.sum_univ_succ] <;> ring

private theorem frame_from_coordinates (X : Cloud) (Y : Fin 10 → Fin 4 → ℝ)
    (hc : (fun i => (X i).ofLp) = Y)
    (hf : ∀ a b : Fin 4, ∑ i, Y i a * Y i b = if a = b then 5 / 2 else 0) :
    frameOperator X = (5 / 2 : ℝ) • 1 := by
  ext a b
  change (∑ i, (fun i => (X i).ofLp) i a * (fun i => (X i).ofLp) i b) = _
  rw [hc, hf]
  by_cases hab : a = b <;> simp [hab]

theorem frameOperator_P : frameOperator P = (5 / 2 : ℝ) • 1 :=
  frame_from_coordinates _ _ coords_P S3N10.frame_Pstar

theorem frameOperator_Q : frameOperator Q = (5 / 2 : ℝ) • 1 :=
  frame_from_coordinates _ _ coords_Q S3N10.frame_Qstar

theorem reference_defects :
    centroidSq P = 0 ∧ frameDefect P = 0 ∧ centroidSq Q = 0 ∧ frameDefect Q = 0 := by
  simp [centroidSq, frameDefect, sum_P_eq_zero, sum_Q_eq_zero, frameOperator_P, frameOperator_Q]

end Riesz10S3
