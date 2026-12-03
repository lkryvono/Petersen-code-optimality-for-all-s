import RieszProof.TailMinorant
import RieszProof.MomentsCloud
import RieszProof.Reference

/-! The unbounded branch for ten-point configurations. -/
noncomputable section
namespace Riesz10S3.Tail
open Moments Finset Set

private theorem sum_shifted {X : Cloud} (hX : IsConfiguration X) :
    (∑ e ∈ edges, shiftedDot X e) = 120 + 3/2*centroidSq X := by
  simp only [shiftedDot, mul_add, mul_one, sum_add_distrib, ← mul_sum, sum_const, edges_card,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [edges, sum_sigma, sum_pair_inner hX]
  ring

private theorem sum_centered_sq {X : Cloud} (hX : IsConfiguration X) :
    (∑ e ∈ edges, (shiftedDot X e-3)^2) = 135/2 + 9/2*frameDefect X := by
  have h (e : EdgeIndex) : (shiftedDot X e-3)^2 = 9*(inner ℝ (X e.1) (X e.2))^2 := by
    unfold shiftedDot; ring
  simp only [h, ← mul_sum]
  rw [edges, sum_sigma, sum_pair_inner_sq hX]
  ring

private theorem shifted_mem {X : Cloud} (hX : IsConfiguration X) {e : EdgeIndex} (he : e ∈ edges) :
    shiftedDot X e ∈ Set.Ico 0 6 := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (X e.1) (X e.2))
  rw [hX.1, hX.1, one_mul] at h
  exact ⟨by unfold shiftedDot; linarith, shiftedDot_lt_six hX he⟩

private theorem poly_gap {X : Cloud} (hX : IsConfiguration X) (p : ℝ) (k : ℕ) (D E : ℝ) :
    (∑ e ∈ edges, minorant p k D E (shiftedDot X e)) -
      15*minorant p k D E 1 - 30*minorant p k D E (7/2) =
      (tailLinear p k D E + 6 * tailQuadratic p k D E)*(3/2 * centroidSq X) +
      tailQuadratic p k D E*(9/2 * frameDefect X) + D*powerGap k X + E*powerGap (k+1) X := by
  let B := tailLinear p k D E
  let C := tailQuadratic p k D E
  have he (x : ℝ) : minorant p k D E x = ((5/6:ℝ)^p-9*C) + (B+6*C)*x +
      C*(x-3)^2 + D*x^k + E*x^(k+1) := by unfold minorant; dsimp [B,C]; ring
  simp only [he, sum_add_distrib, sum_const, edges_card, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum,
    sum_shifted hX, sum_centered_sq hX, one_pow, powerGap]
  dsimp [B,C]
  ring

/-- At equality the linear and quadratic moments saturate and each pair lies
at a contact. The power inequalities are the four-seed polynomial comparison
of A2 after lifting to integer exponents. -/
theorem weak_contacts {X : Cloud} (hX : IsConfiguration X) {p : ℝ} (hp : 15/4 ≤ p)
    (hpower : ∀ n : ℕ, 7 ≤ n → 0 ≤ powerGap n X) (hweak : gap p X ≤ 0) :
    centroidSq X = 0 ∧ frameDefect X = 0 ∧
      ∀ e ∈ edges, shiftedDot X e = 0 ∨ shiftedDot X e = 1 ∨ shiftedDot X e = 7/2 := by
  obtain ⟨k, D, E, hk, hD, hE, hQ, hLin, hmin⟩ := tail_minorant hp
  have hm1 := (hmin 1 (by constructor <;> norm_num)).2.mpr (Or.inr (Or.inl rfl))
  have hmr := (hmin (7/2) (by constructor <;> norm_num)).2.mpr (Or.inr (Or.inr rfl))
  let err := fun e => potential p (shiftedDot X e) - minorant p k D E (shiftedDot X e)
  have herr : ∀ e ∈ edges, 0 ≤ err e :=
    fun e he => sub_nonneg.mpr (hmin _ (shifted_mem hX he)).1
  have hsum := Finset.sum_nonneg herr
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hF := frameDefect_nonneg X
  have tC := mul_nonneg hLin.le (mul_nonneg (show (0:ℝ) ≤ 3/2 by norm_num) hC)
  have tF := mul_nonneg hQ.le (mul_nonneg (show (0:ℝ) ≤ 9/2 by norm_num) hF)
  have tD := mul_nonneg hD (hpower k hk)
  have tE := mul_nonneg hE (hpower (k+1) (by omega))
  have hpoly := poly_gap hX p k D E
  rw [hm1, hmr] at hpoly
  norm_num [potential] at hpoly
  have hgap : gap p X = (∑ e ∈ edges, err e) +
      (tailLinear p k D E + 6 * tailQuadratic p k D E)*(3/2 * centroidSq X) +
      tailQuadratic p k D E*(9/2 * frameDefect X) + D*powerGap k X + E*powerGap (k+1) X := by
    dsimp [err, gap, potential, Moments.f]
    rw [sum_sub_distrib]
    linarith only [hpoly]
  have eC : (tailLinear p k D E + 6 * tailQuadratic p k D E)*(3/2 * centroidSq X) = 0 := by
    linarith only [hweak,hgap,hsum,tC,tF,tD,tE]
  have eF : tailQuadratic p k D E*(9/2 * frameDefect X) = 0 := by
    linarith only [hweak,hgap,hsum,tC,tF,tD,tE]
  have esum : (∑ e ∈ edges, err e) = 0 := by linarith only [hweak,hgap,hsum,tC,tF,tD,tE]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hLin.ne'] using eC
  · simpa [hQ.ne'] using eF
  · intro e he
    have heq := (sum_eq_zero_iff_of_nonneg herr).1 esum e he
    exact (hmin _ (shifted_mem hX he)).2.mp (sub_eq_zero.mp heq).symm

/-- A competitor in the unbounded tail must be centered and have precisely
the two allowed inner products. An antipodal pair is excluded by its
strictly positive contribution to the summed contact polynomial. -/
theorem weak_two_distances {X : Cloud} (hX : IsConfiguration X) {p : ℝ} (hp : 15/4 ≤ p)
    (hpower : ∀ n : ℕ, 7 ≤ n → 0 ≤ powerGap n X) (hweak : gap p X ≤ 0) :
    (∑ i, X i) = 0 ∧ ∀ i j : Fin 10, i ≠ j →
      inner ℝ (X i) (X j) = -2/3 ∨ inner ℝ (X i) (X j) = 1/6 := by
  obtain ⟨hC,hF,hcontacts⟩ := weak_contacts hX hp hpower hweak
  let g (t : ℝ) := (t-1)*(t-7/2)
  have hident (t : ℝ) : g t = (t-3)^2 + (3/2)*t - 11/2 := by dsimp [g]; ring
  have hsum : (∑ e ∈ edges, g (shiftedDot X e)) = 0 := by
    simp only [hident, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, edges_card,
      nsmul_eq_mul, Nat.cast_ofNat, sum_shifted hX, sum_centered_sq hX, hC, hF]
    norm_num
  have hG (e) (he : e ∈ edges) : 0 ≤ g (shiftedDot X e) := by
    rcases hcontacts e he with h | h | h <;> norm_num [g, h]
  have hdot {i j : Fin 10} (hij : i < j) :
      inner ℝ (X i) (X j) = -2/3 ∨ inner ℝ (X i) (X j) = 1/6 := by
    let e : EdgeIndex := ⟨i,j⟩
    have he : e ∈ edges := mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hij⟩
    have hz := (sum_eq_zero_iff_of_nonneg hG).1 hsum e he
    rcases hcontacts e he with h | h | h
    · norm_num [g,h] at hz
    · left; dsimp [e, shiftedDot] at h; linarith
    · right; dsimp [e, shiftedDot] at h; linarith
  refine ⟨?_, ?_⟩
  · apply norm_eq_zero.mp
    unfold centroidSq at hC
    nlinarith only [hC, norm_nonneg (∑ i, X i)]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdot h
    · rw [real_inner_comm]; exact hdot h

theorem reference_as_sum (p : ℝ) :
    energy (2*p) P = (3/10 : ℝ)^p*(15+30*2^p) := by
  rw [energy_P, show -(2*p)/2 = -p by ring, Real.rpow_neg_eq_inv_rpow,
    Real.rpow_neg_eq_inv_rpow, show (10/3 : ℝ)⁻¹ = 3/10 by norm_num,
    show (5/3 : ℝ)⁻¹ = 3/10*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  ring

theorem gap_nonpos_of_weak {p : ℝ} {X : Cloud} (hX : IsConfiguration X)
    (hweak : energy (2*p) X ≤ energy (2*p) P) : gap p X ≤ 0 := by
  rw [energy_eq_pair_sum p hX, reference_as_sum] at hweak
  have h := le_of_mul_le_mul_left hweak (Real.rpow_pos_of_pos (by norm_num) p)
  unfold gap
  linarith only [h]

end Riesz10S3.Tail
