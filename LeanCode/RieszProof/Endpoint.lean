import RieszProof.Basic
import S3N10.HarmonicTheorem

noncomputable section

namespace Riesz10S3

theorem energy_two_eq_harmonic (X : Cloud) : energy 2 X = Harmonic10S3.E X := by
  simp only [energy, Harmonic10S3.E, Finset.filter_lt_eq_Ioi, Real.rpow_neg (norm_nonneg _),
    Real.rpow_two, dist_eq_norm, one_div]

/-- The explicit reference configurations and the full equality classification at the endpoint. -/
theorem harmonic_endpoint :
    IsConfiguration P ∧ IsConfiguration Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, IsConfiguration X →
      45 / 2 ≤ energy 2 X ∧ (energy 2 X = 45 / 2 ↔ Congruent X P ∨ Congruent X Q) :=
  let h := Harmonic10S3.harmonic_energy_10_points_S3
  ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, fun X hX => by
    exact (by simpa only [energy_two_eq_harmonic, h.2] using h.1.2.2.2.2 X hX :
      45 / 2 ≤ energy 2 X ∧ (energy 2 X = 45 / 2 ↔
        Harmonic10S3.Congruent X Harmonic10S3.P ∨ Harmonic10S3.Congruent X Harmonic10S3.Q))⟩

private theorem pentagons_orthogonal_pair : inner ℝ (Q 0) (Q 5) = 0 := by
  simp [Q, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply]

/-- Harmonic equality and the absence of an orthogonal pair identify the Petersen orbit. -/
theorem congruent_P_of_harmonic_no_orthogonal {X : Cloud} (hX : IsConfiguration X)
    (hE : energy 2 X = 45 / 2)
    (hinner : ∀ i j : Fin 10, i ≠ j → inner ℝ (X i) (X j) ≠ 0) : Congruent X P := by
  rcases ((harmonic_endpoint.2.2.2 X hX).2.mp hE) with h | ⟨U, σ, h⟩
  · exact h
  · have hne : σ.symm 0 ≠ σ.symm 5 := σ.symm.injective.ne (by decide)
    apply False.elim (hinner _ _ hne ?_)
    rw [h, h, σ.apply_symm_apply, σ.apply_symm_apply, U.inner_map_map, pentagons_orthogonal_pair]

end Riesz10S3
