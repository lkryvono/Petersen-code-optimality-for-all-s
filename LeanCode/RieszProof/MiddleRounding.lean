import S3N10.CellP

/-! Integer rigidity of the rounded Gram at the strict radius used for Riesz energies.
The incidence counting argument adapts the bundled S3N10.CellP.graph_of_frame. -/

namespace Riesz10S3.Middle

open Finset S3N10 S3N10.CellP

/-- Entrywise error below 5/12 in the tight-frame identity for the rounded
Gram forces the deep adjacency graph to be Petersen up to relabeling (A8). -/
theorem rounded_gram_petersen (R : Fin 10 → Fin 10 → Bool) (hsymm : ∀ i j, R i j = R j i)
    (hirr : ∀ i, R i i = false)
    (hf : ∀ i j, |∑ k, tst R i k * tst R k j - 5 / 2 * tst R i j| < 5 / 12) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, R (σ i) (σ j) = gadj petersenCode i j := by
  have hdeg : ∀ i, ((univ.filter (fun k => R i k = true)).card : ℝ) = ∑ k, ind R i k :=
    fun i => Finset.natCast_card_filter _ _
  have hcom : ∀ i j, ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ)
      = ∑ k, ind R i k * ind R k j := by
    intro i j
    rw [Finset.natCast_card_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold ind
    rw [hsymm k j]
    by_cases h1 : R i k = true <;> by_cases h2 : R j k = true <;> simp [h1, h2]
  have hG (i j : Fin 10) :
      |5 / 36 - 5 / 36 * (∑ k, ind R i k + ∑ k, ind R j k)
       + 25 / 36 * (∑ k, ind R i k * ind R k j + ind R i j - 2 * dl i j)| < 5 / 12 := by
    simpa only [tst_mul_sum R hsymm i j] using hf i j
  -- every label has three neighbours
  have hreg : ∀ i, (univ.filter (fun k => R i k = true)).card = 3 := by
    intro i
    have h := abs_lt.1 (hG i i)
    have e : ∑ k, ind R i k * ind R k i = ∑ k, ind R i k :=
      sum_congr rfl fun k _ => by
        have : ind R k i = ind R i k := by
          unfold ind
          rw [hsymm]
        rw [this, ind_mul_self]
    rw [e, ind_false (by rw [hirr i]; simp), dl_self, ← hdeg i] at h
    have a : (2 : ℝ) < (univ.filter (fun k => R i k = true)).card := by linarith [h.1]
    have b : ((univ.filter (fun k => R i k = true)).card : ℝ) < 4 := by linarith [h.2]
    have a' : 2 < (univ.filter (fun k => R i k = true)).card := by exact_mod_cast a
    have b' : (univ.filter (fun k => R i k = true)).card < 4 := by exact_mod_cast b
    omega
  have hreg' : ∀ i, ∑ k, ind R i k = 3 := by
    intro i
    rw [← hdeg i, hreg i]
    norm_num
  apply petersen_classify R hsymm hirr hreg
  · -- two neighbours have no common neighbour
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rw [hirr i] at hij
      exact Bool.false_ne_true hij
    have h := abs_lt.1 (hG i j)
    rw [hreg' i, hreg' j, ind_true hij, dl_ne hne, ← hcom i j] at h
    have b : ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ) < 1 := by linarith [h.2]
    have b' : (univ.filter (fun k => R i k = true ∧ R j k = true)).card < 1 := by exact_mod_cast b
    have hc : (univ.filter (fun k => R i k = true ∧ R j k = true)).card = 0 := by omega
    intro k hk
    have hmem : k ∈ univ.filter (fun k => R i k = true ∧ R j k = true) := mem_filter.2 ⟨mem_univ k, hk⟩
    rw [Finset.card_eq_zero.1 hc] at hmem
    exact absurd hmem (Finset.notMem_empty k)
  · -- two distinct labels that are not neighbours have exactly one common neighbour
    intro i j hne hij
    have h := abs_lt.1 (hG i j)
    rw [hreg' i, hreg' j, ind_false (by rw [hij]; simp), dl_ne hne, ← hcom i j] at h
    have a : (0 : ℝ) < (univ.filter (fun k => R i k = true ∧ R j k = true)).card := by linarith [h.1]
    have b : ((univ.filter (fun k => R i k = true ∧ R j k = true)).card : ℝ) < 2 := by linarith [h.2]
    have a' : 0 < (univ.filter (fun k => R i k = true ∧ R j k = true)).card := by exact_mod_cast a
    have b' : (univ.filter (fun k => R i k = true ∧ R j k = true)).card < 2 := by exact_mod_cast b
    omega

private theorem dot_abs_le {a b : Fin 10 → ℝ} {A B K : ℝ}
    (ha : ∑ i, a i ^ 2 ≤ A) (hb : ∑ i, b i ^ 2 ≤ B)
    (hk : 0 ≤ K) (hprod : A * B ≤ K ^ 2) : |∑ i, a i * b i| ≤ K :=
  abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ a b).trans
    ((mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by
      linarith only [ha, sum_nonneg (s := univ) (fun i _ => sq_nonneg (a i))])).trans hprod)) hk

/-- Frobenius error and the unrounded frame residual suffice to apply integer rigidity.
Bounding each row by Cauchy--Schwarz avoids using the operator norm for this step. -/
theorem rounded_gram_of_frobenius (R : Fin 10 → Fin 10 → Bool)
    (hsymm : ∀ i j, R i j = R j i) (hirr : ∀ i, R i i = false)
    (t d : Fin 10 → Fin 10 → ℝ) (hd : ∀ i j, d i j = d j i)
    (ht : ∀ i j, t i j = tst R i j + d i j)
    (hD : ∑ i, ∑ j, d i j ^ 2 ≤ 0.00123)
    (hT : ∀ i j, |∑ k, t i k * t k j - 5 / 2 * t i j| ≤ 0.044) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, R (σ i) (σ j) = gadj petersenCode i j := by
  have hdrow (i : Fin 10) : ∑ k, d i k ^ 2 ≤ 0.00123 :=
    (single_le_sum (s := univ) (f := fun i => ∑ k, d i k ^ 2)
      (fun j _ => sum_nonneg fun k _ => sq_nonneg (d j k)) (mem_univ i)).trans hD
  have hdcol (j : Fin 10) : ∑ k, d k j ^ 2 ≤ 0.00123 := by
    simpa only [fun k => hd k j] using hdrow j
  have helem (i j : Fin 10) : |d i j| ≤ 0.036 := abs_le_of_sq_le_sq
    ((single_le_sum (s := univ) (f := fun j => d i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)).trans
      ((hdrow i).trans (by norm_num))) (by norm_num)
  have hsrow (i : Fin 10) : ∑ k, tst R i k ^ 2 ≤ 10 := by
    calc ∑ k, tst R i k ^ 2 ≤ ∑ _ : Fin 10, (1 : ℝ) ^ 2 := sum_le_sum fun k _ =>
          sq_le_sq.mpr (by simpa using abs_tst_le R i k)
         _ = 10 := by simp
  have hscol (j : Fin 10) : ∑ k, tst R k j ^ 2 ≤ 10 := by
    simpa only [fun k => tst_symm hsymm k j] using hsrow j
  apply rounded_gram_petersen R hsymm hirr
  intro i j
  have h1 := abs_le.mp (dot_abs_le (hsrow i) (hdcol j) (K := 0.112)
    (by norm_num) (by norm_num))
  have h2 := abs_le.mp (dot_abs_le (hdrow i) (hscol j) (K := 0.112)
    (by norm_num) (by norm_num))
  have h3 := abs_le.mp (dot_abs_le (hdrow i) (hdcol j) (K := 0.00123)
    (by norm_num) (by norm_num))
  have hs : ∑ k, t i k * t k j = ∑ k, (tst R i k * tst R k j + tst R i k * d k j
      + d i k * tst R k j + d i k * d k j) :=
    sum_congr rfl fun k _ => by rw [ht i k, ht k j]; ring
  simp only [sum_add_distrib] at hs
  have hframe := abs_le.mp (hT i j)
  have hde := abs_le.mp (helem i j)
  apply abs_lt.mpr
  constructor <;> linarith only [hs, ht i j, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    hframe.1, hframe.2, hde.1, hde.2]

end Riesz10S3.Middle
