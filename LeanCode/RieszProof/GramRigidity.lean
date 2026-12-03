import RieszProof.Endpoint
import RieszProof.Reference

noncomputable section
namespace Riesz10S3

/-- On the two allowed inner products the harmonic potential is affine.
Summing it leaves just the squared norm of the centroid sum. -/
theorem harmonic_two_distance_formula {X : Cloud} (hX : IsConfiguration X)
    (hG : ∀ i j : Fin 10, i ≠ j →
      inner ℝ (X i) (X j) = -2 / 3 ∨ inner ℝ (X i) (X j) = 1 / 6) :
    energy 2 X = 45 / 2 + 9 / 50 * ‖∑ i, X i‖ ^ 2 := by
  have pair (i j : Fin 10) : dist (X i) (X j) ^ (-2 : ℝ) =
      27 / 50 + 9 / 25 * inner ℝ (X i) (X j) - (if i = j then 9 / 10 else 0) := by
    by_cases hij : i = j
    · subst j
      norm_num [real_inner_self_eq_norm_sq, hX.1]
    · rw [if_neg hij, Real.rpow_neg dist_nonneg, Real.rpow_two, dist_eq_norm,
        norm_sub_sq_real, hX.1 i, hX.1 j]
      rcases hG i j hij with h | h <;> rw [h] <;> norm_num
  have h := (double_energy 2 (by norm_num) X).symm
  simp only [pair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq] at h
  norm_num at h
  linarith

/-- A centered unit configuration supported on the two Petersen inner products is Petersen. -/
theorem congruent_P_of_centered_two_distance {X : Cloud} (hX : IsConfiguration X)
    (hc : ∑ i, X i = 0)
    (hG : ∀ i j : Fin 10, i ≠ j →
      inner ℝ (X i) (X j) = -2 / 3 ∨ inner ℝ (X i) (X j) = 1 / 6) : Congruent X P := by
  refine congruent_P_of_harmonic_no_orthogonal hX ?_ (fun i j hij => ?_)
  · simpa [hc] using harmonic_two_distance_formula hX hG
  · rcases hG i j hij with h | h <;> rw [h] <;> norm_num

end Riesz10S3
