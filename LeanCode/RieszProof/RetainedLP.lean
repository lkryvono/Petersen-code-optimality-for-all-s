import RieszProof.Geometry
import RieszProof.ConformalBounds
import S3N10.Separation

noncomputable section
namespace Riesz10S3
open Finset Moments S3N10

def harmonicLPSlack (X : Cloud) (q : EdgeIndex) : ℝ :=
  dist (X q.1) (X q.2)^(-2:ℝ) - sepG (inner ℝ (X q.1) (X q.2))

private theorem pair_bounds {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex} (hq : q ∈ edges) :
    -1 ≤ inner ℝ (X q.1) (X q.2) ∧ inner ℝ (X q.1) (X q.2) < 1 := by
  have ht := abs_le.mp (abs_real_inner_le_norm (X q.1) (X q.2))
  have hlt := (inner_lt_one_iff_real_of_norm_eq_one (hX.1 q.1) (hX.1 q.2)).mpr
    (hX.2.ne (mem_Ioi.mp (mem_sigma.mp hq).2).ne)
  exact ⟨by simpa [hX.1] using ht.1, hlt⟩

theorem harmonic_slack_of_scalar {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex}
    (hq : q ∈ edges) (u : ℝ)
    (h : 0 ≤ 1 - (2-2*inner ℝ (X q.1) (X q.2))*(sepG (inner ℝ (X q.1) (X q.2)) + u)) :
    u ≤ harmonicLPSlack X q := by
  have hd : ‖X q.1 - X q.2‖^2 = 2-2*inner ℝ (X q.1) (X q.2) := by
    rw [norm_sub_sq_real, hX.1, hX.1]; ring
  unfold harmonicLPSlack
  rw [Real.rpow_neg dist_nonneg, Real.rpow_two, dist_eq_norm, hd, ← one_div, le_sub_iff_add_le,
    le_div_iff₀ (by linarith [(pair_bounds hX hq).2])]
  linarith only [h]

theorem harmonicLPSlack_nonneg {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex}
    (hq : q ∈ edges) : 0 ≤ harmonicLPSlack X q := by
  refine harmonic_slack_of_scalar hX hq 0 ?_
  simpa using sep_h_nonneg (pair_bounds hX hq).1 (pair_bounds hX hq).2.le

theorem harmonicLPSlack_mark {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex}
    (hq : q ∈ edges) (hT : 0.57 ≤ inner ℝ (X q.1) (X q.2)) : sepChi ≤ harmonicLPSlack X q :=
  harmonic_slack_of_scalar hX hq _ (sep_hchi_nonneg (by linarith only [hT]) (pair_bounds hX hq).2.le)

private theorem sum_sepG_retained {X : Cloud} (hX : IsConfiguration X) :
    100*(10618564047083941/17179869184000000:ℝ) +
      (345155379865/1099511627776)*(2*centroidSq X) +
      (394181465773/3298534883328)*(4*frameDefect X) ≤
      ∑ i, ∑ j, sepG (inner ℝ (X i) (X j)) := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  have h1 : (∑ i, ∑ j, 2*t i j) = 2*centroidSq X := by
    simp only [t, centroidSq, ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have h2 : (∑ i, ∑ j, (4*(t i j)^2 - 1)) = 4*frameDefect X := by
    have ha := sum_ordered_sym (fun i j => (t i j)^2)
      (fun i j => congrArg (fun x : ℝ => x^2) (real_inner_comm _ _))
    have hd : ∑ i, (t i i)^2 = 10 := by simp [t, hX.1]
    rw [hd, show (∑ i, ∑ j ∈ Ioi i, (t i j)^2) = (frameDefect X+15)/2 from sum_pair_inner_sq hX] at ha
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] 
    norm_num
    linarith
  have h3 := CAP.LP.M3_nonneg X hX.1
  have h6 := M6_nonneg X hX.1
  have he : (∑ i, ∑ j, sepG (t i j)) =
      100*(10618564047083941/17179869184000000) +
      (345155379865/1099511627776)*(∑ i, ∑ j, 2*t i j) +
      (394181465773/3298534883328)*(∑ i, ∑ j, (4*(t i j)^2 - 1)) +
      (28646253585/1099511627776)*(∑ i, ∑ j, (8*(t i j)^3 - 4*t i j)) +
      (6003421427/7696581394432)*(∑ i, ∑ j, U6 (t i j)) := by
    unfold sepG CAP.LP.gpoly
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h2] at he
  change _ ≤ ∑ i, ∑ j, sepG (t i j)
  rw [he]
  unfold t
  linarith only [h3, h6]

/-- The harmonic LP keeps both low moments and every individual pair slack. -/
theorem harmonic_LP_retained {X : Cloud} (hX : IsConfiguration X) :
    0.313*centroidSq X + 0.238*frameDefect X - sepChi + ∑ q ∈ edges, harmonicLPSlack X q <
      harmonicGap X := by
  have hd : ∀ i, inner ℝ (X i) (X i) = 1 := fun i => by simp [hX.1]
  have hg := sum_ordered_sym (fun i j => sepG (inner ℝ (X i) (X j)))
    (fun i j => congrArg sepG (real_inner_comm _ _))
  simp only [hd, sepG_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hg
  have hG := sum_sepG_retained hX
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hF := frameDefect_nonneg X
  simp only [edges, sum_sigma, harmonicLPSlack, sum_sub_distrib, harmonicGap, energy, sepChi]
  linarith only [hg, hG, hC, hF]

theorem harmonic_LP_unmarked {X : Cloud} (hX : IsConfiguration X) :
    0.313*centroidSq X + 0.238*frameDefect X - 1/6 < harmonicGap X := by
  have h := harmonic_LP_retained hX
  have hs := sum_nonneg (fun q hq => harmonicLPSlack_nonneg hX hq)
  unfold sepChi at h
  linarith

theorem harmonic_LP_marked {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex} (hq : q ∈ edges)
    (hT : 0.57 ≤ inner ℝ (X q.1) (X q.2)) :
    0.313*centroidSq X + 0.238*frameDefect X < harmonicGap X := by
  have hpay := (harmonicLPSlack_mark hX hq hT).trans
    (single_le_sum (fun q hq => harmonicLPSlack_nonneg hX hq) hq)
  linarith only [harmonic_LP_retained hX, hpay]

end Riesz10S3

