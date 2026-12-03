import RieszProof.Superharmonic
import Subharmonic.Main

/-!
# Sharp signed Riesz energy for ten points on the three-sphere

The theorem at the end joins the two open exponent ranges at the harmonic
exponent. Each pair of sites contributes once. At zero the potential is
logarithmic. Negative exponents allow repeated sites.
-/

noncomputable section
namespace PetersenRiesz.Verified

abbrev Cloud := Riesz10S3.Cloud
abbrev P := Riesz10S3.P
abbrev Q := Riesz10S3.Q
abbrev Congruent := Riesz10S3.Congruent
abbrev Admissible := Subharmonic.Admissible
abbrev energy := Subharmonic.energy

/-- The pentagon value below 2, the common value at 2, and the Petersen value above 2. -/
def minimumValue (s : ℝ) : ℝ :=
  if s < 2 then Subharmonic.minimumValue s
  else if s = 2 then 45 / 2
  else 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)

private theorem energy_positive {s : ℝ} (hs : 0 < s) (X : Cloud) :
    energy s X = Riesz10S3.energy s X := by
  simp only [energy, Subharmonic.energy, Subharmonic.pairSum, Subharmonic.pairPotential,
    if_neg hs.ne', if_pos hs, Riesz10S3.energy]

/-- The sharp lower bound and every minimizing orbit for each real exponent above −2. -/
theorem riesz_minimizers (s : ℝ) (hs : -2 < s) :
    Admissible s P ∧ Admissible s Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, Admissible s X →
      minimumValue s ≤ energy s X ∧
        (energy s X = minimumValue s ↔
          (2 ≤ s ∧ Congruent X P) ∨ (s ≤ 2 ∧ Congruent X Q)) :=
  let h := Riesz10S3.riesz_minimizers
  ⟨⟨h.1.1, fun _ => h.1.2⟩, Subharmonic.admissible_Q s, h.2.2.1, fun X hX =>
    if hlo : s < 2 then by
      simpa only [minimumValue, if_pos hlo, not_le.mpr hlo, hlo.le, false_and,
        true_and, false_or] using (Subharmonic.pentagons_minimize s hs hlo X hX).2.2
    else if heq : s = 2 then by
      subst s
      simpa only [minimumValue, lt_irrefl, if_false, if_true, le_refl, true_and,
        energy_positive (by norm_num : (0 : ℝ) < 2)] using
        h.2.2.2.2 X ⟨hX.1, hX.2 (by norm_num)⟩
    else
      have hhi : 2 < s := lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm heq)
      have hpos : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hhi
      by
        simpa only [minimumValue, if_neg hlo, if_neg heq, hhi.le, true_and,
          not_le.mpr hhi, false_and, or_false, energy_positive hpos] using
          h.2.2.2.1 s hhi X ⟨hX.1, hX.2 hpos.le⟩⟩

end PetersenRiesz.Verified
