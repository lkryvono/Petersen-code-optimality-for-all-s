import Subharmonic.Basic
import RieszProof.ReferenceFrames
import S3N10.CellP

/-! Exact sums over the three shells of the pentagon configuration. -/
noncomputable section
namespace Subharmonic
open Finset Real

theorem Q_eq_pt : Q = S3N10.pt S3N10.Qstar :=
  congrArg S3N10.pt Riesz10S3.coords_Q

theorem admissible_Q (s : ℝ) : Admissible s Q :=
  Q_eq_pt.symm ▸ ⟨(S3N10.onSphere_iff _).mp S3N10.onSphere_Qstar,
    fun _ => (S3N10.injective_pt _).mpr S3N10.injective_Qstar⟩

private abbrev sameRing (i j : Fin 10) : Prop := Nat.blt i 5 = Nat.blt j 5
private abbrev neighbor (i j : Fin 10) : Prop :=
  (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4

private theorem count_shells (a b c : ℝ) :
    pairSum (fun i j => if sameRing i j then (if neighbor i j then a else c) else b)
      = 10 * a + 25 * b + 10 * c := by
  have h₁ : (∑ i : Fin 10, (((Ioi i).filter (sameRing i)).filter (neighbor i)).card) = 10 := by decide +kernel
  have h₂ : (∑ i : Fin 10, ((Ioi i).filter fun j => ¬sameRing i j).card) = 25 := by decide +kernel
  have h₃ : (∑ i : Fin 10, (((Ioi i).filter (sameRing i)).filter fun j => ¬neighbor i j).card) = 10 := by decide +kernel
  simpa only [pairSum, sum_ite, sum_const, nsmul_eq_mul, sum_add_distrib,
    ← sum_mul, ← Nat.cast_sum, h₁, h₂, h₃, Nat.cast_ofNat] using
    (show 10 * a + 10 * c + 25 * b = 10 * a + 25 * b + 10 * c by ring)

private theorem sum_gram_Q (f : ℝ → ℝ) :
    pairSum (fun i j => f (inner ℝ (Q i) (Q j))) =
      10 * f ((√5 - 1)/4) + 25 * f 0 + 10 * f (-(√5 + 1)/4) := by
  have hne : ∀ i j : Fin 10, i < j → sameRing i j → (i.val+10-j.val)%5 ≠ 0 := by decide +kernel
  refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_) (count_shells _ _ _)
  dsimp only
  rw [Q_eq_pt, S3N10.inner_pt, S3N10.dot_Qstar, S3N10.gQ]
  simp only [sameRing, neighbor]
  by_cases hs : Nat.blt i 5 = Nat.blt j 5
  · rw [if_pos hs, if_pos hs, if_neg (hne _ _ (mem_Ioi.mp hj) hs)]
    split <;> rfl
  · rw [if_neg hs, if_neg hs]

theorem zSum_Q (f : ℝ → ℝ) :
    zSum Q f = 10 * f ((3 + √5)/8) + 25 * f (1/2) + 10 * f ((3 - √5)/8) := by
  unfold zSum z
  convert sum_gram_Q (fun t => f ((1+t)/2)) using 1
  ring_nf

theorem dist_sq_sum_Q (f : ℝ → ℝ) :
    pairSum (fun i j => f (dist (Q i) (Q j) ^ 2)) =
      10 * f ((5-√5)/2) + 25 * f 2 + 10 * f ((5+√5)/2) := by
  have hd (i j) : dist (Q i) (Q j)^2 = 2 - 2 * inner ℝ (Q i) (Q j) := by
    rw [dist_eq_norm, norm_sub_sq_real, (admissible_Q 0).1 i, (admissible_Q 0).1 j]
    ring
  simp_rw [hd]
  convert sum_gram_Q (fun t => f (2-2*t)) using 1
  ring_nf

theorem energy_congruent (s : ℝ) {X Y : Cloud} (h : Congruent X Y) :
    energy s X = energy s Y := by
  obtain ⟨U, σ, hU⟩ := h
  have hdist (i j) : dist (X i) (X j) = dist (Y (σ i)) (Y (σ j)) := by
    rw [hU i, hU j, U.dist_map]
  simpa only [energy, pairSum, hdist, S3N10.CellP.pairSum, filter_lt_eq_Ioi] using
    S3N10.CellP.pairSum_perm (fun i j => pairPotential s (dist (Y i) (Y j)))
      (fun i j => congrArg (pairPotential s) (dist_comm _ _)) σ

private theorem pow_chord (d s : ℝ) (hd : 0 ≤ d) : d ^ (-s) = (d ^ 2) ^ (-s / 2) := by
  rw [← Real.rpow_natCast_mul hd]
  congr 1
  ring

theorem energy_Q (s : ℝ) : energy s Q = minimumValue s := by
  by_cases hs : s = 0
  · subst s
    have h := dist_sq_sum_Q (fun u => -Real.log u / 2)
    have hprod : ((5-√5)/2)*((5+√5)/2) = 5 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
    have hlog := Real.log_mul (left_ne_zero_of_mul (by simp [hprod] : ((5-√5)/2)*((5+√5)/2) ≠ 0))
      (right_ne_zero_of_mul (by simp [hprod] : ((5-√5)/2)*((5+√5)/2) ≠ 0))
    simp only [hprod] at hlog
    simp only [Real.log_pow, Nat.cast_ofNat] at h
    have hcancel (r : ℝ) : -(2*r)/2 = -r := by ring
    simp only [hcancel] at h
    unfold energy minimumValue pairPotential
    simp only [if_true]
    linarith only [h, hlog]
  · have h := dist_sq_sum_Q (fun u => u ^ (-s / 2))
    simp only [← pow_chord _ _ dist_nonneg] at h
    by_cases hp : 0 < s
    · simpa [energy, minimumValue, pairPotential, hs, hp] using h
    · simpa [energy, minimumValue, pairPotential, hs, hp, pairSum, sum_neg_distrib] using congrArg Neg.neg h

end Subharmonic
