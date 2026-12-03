import RieszProof.MiddleCores
import RieszProof.ScalarCert

/-! The four shell incidence bounds and the weighted centroid comparison of A17. -/

noncomputable section
namespace Riesz10S3.Middle
open S3N10 Finset S3N10.CellP

def shiftedDot (X : Fin 10 → E4) (i j : Fin 10) : ℝ := 3 * (1 + inner ℝ (X i) (X j))

def shellCount (X : Fin 10 → E4) (b : ℝ) : ℕ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), if shiftedDot X i j < b then 1 else 0

theorem shellCount_real (X : Fin 10 → E4) (b : ℝ) :
    (shellCount X b : ℝ) = pairSum (fun i j => if shiftedDot X i j < b then 1 else 0) := by
  simp [shellCount, pairSum, Nat.cast_ite]

private def neighbors (X : Fin 10 → E4) (b : ℝ) (i : Fin 10) :=
  univ.filter (fun j => i ≠ j ∧ shiftedDot X i j < b)

private theorem count_of_degree {X : Fin 10 → E4} {b : ℝ} {D : ℕ}
    (hdeg : ∀ i, (neighbors X b i).card ≤ D) : 2 * shellCount X b ≤ 10 * D := by
  let f (i j : Fin 10) : ℝ := if i ≠ j ∧ shiftedDot X i j < b then 1 else 0
  have hs (i j : Fin 10) : f i j = f j i := by
    simp only [f, shiftedDot, ne_comm (a := i) (b := j), real_inner_comm (X i) (X j)]
  have hsum : ∑ i, ∑ j, f i j = 2 * pairSum f := sum_all_eq f hs (fun i => by simp [f])
  have hdeg' (i : Fin 10) : ∑ j, f i j ≤ D := by
    have hh : ((neighbors X b i).card : ℝ) = ∑ j, f i j := natCast_card_filter _ _
    exact hh.ge.trans (by exact_mod_cast hdeg i)
  have hbound := sum_le_sum (s := (univ : Finset (Fin 10))) (fun i _ => hdeg' i)
  have hcount : pairSum f = shellCount X b := by
    rw [shellCount_real]
    exact pairSum_congr fun i j hij => by simp [f, hij.ne]
  rw [hsum, hcount] at hbound
  simpa using (show 2 * shellCount X b ≤ 10 * D by exact_mod_cast (by simpa using hbound : (2 : ℝ) * shellCount X b ≤ 10 * D))

/-- The .34 shell is a matching. -/
theorem shell_count_034 {X : Fin 10 → E4} (hx : ∀ i, ‖X i‖ = 1) (hs : Separated X) :
    shellCount X 0.34 ≤ 5 := by
  have hd (i : Fin 10) : (neighbors X 0.34 i).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {j k} hj hk => ?_
    by_contra hne
    have hj' := (mem_filter.mp hj).2.2
    have hk' := (mem_filter.mp hk).2.2
    have bound := Cover.inner_ge_of_two_le (hx i) (hx j) (hx k) (c := -133 / 150) (by norm_num)
      (by dsimp [shiftedDot] at hj'; linarith) (by dsimp [shiftedDot] at hk'; linarith)
    linarith only [bound, hs j k hne]
  have h := count_of_degree hd
  omega

/-- Excluding three mutual high dots bounds the degree below the .42 shell by two. -/
theorem shell_count_042 {X : Fin 10 → E4} (hx : ∀ i, ‖X i‖ = 1)
    (hh : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      0.479 ≤ inner ℝ (X a) (X b) → 0.479 ≤ inner ℝ (X a) (X c) → 0.479 ≤ inner ℝ (X b) (X c) → False) :
    shellCount X 0.42 ≤ 10 := by
  have hd (i : Fin 10) : (neighbors X 0.42 i).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
    have high (u v : Fin 10) (hu : u ∈ neighbors X 0.42 i) (hv : v ∈ neighbors X 0.42 i) :
        0.479 ≤ inner ℝ (X u) (X v) := by
      have hu' := (mem_filter.mp hu).2.2
      have hv' := (mem_filter.mp hv).2.2
      have bound := Cover.inner_ge_of_two_le (hx i) (hx u) (hx v) (c := -0.86) (by norm_num)
        (by dsimp [shiftedDot] at hu'; linarith) (by dsimp [shiftedDot] at hv'; linarith)
      linarith only [bound]
    exact hh a b c hab hac hbc (high a b ha hb) (high a c ha hc) (high b c hb hc)
  have h := count_of_degree hd
  omega

private theorem counting_squares {X : Fin 10 → E4} {b : ℝ} (hb : b ≤ 3) :
    (1 - b / 3) ^ 2 * shellCount X b ≤ pairSum (fun i j => inner ℝ (X i) (X j) ^ 2) := by
  rw [shellCount_real, ← pairSum_mul_left]
  refine pairSum_le fun i j _ => ?_
  split_ifs with h
  · dsimp [shiftedDot] at h
    have := pow_le_pow_left₀ (show 0 ≤ 1 - b / 3 by linarith) (show 1 - b / 3 ≤ -inner ℝ (X i) (X j) by linarith) 2
    simpa using this
  · simpa using sq_nonneg (inner ℝ (X i) (X j))

theorem shell_count_squares {X : Fin 10 → E4}
    (h : pairSum (fun i j => inner ℝ (X i) (X j) ^ 2) < 7.964) :
    shellCount X 0.66 ≤ 13 ∧ shellCount X 1.05 ≤ 18 := by
  have a : (shellCount X 0.66 : ℝ) < 14 := by linarith only [counting_squares (X := X) (b := 0.66) (by norm_num), h]
  have b : (shellCount X 1.05 : ℝ) < 19 := by linarith only [counting_squares (X := X) (b := 1.05) (by norm_num), h]
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast a), Nat.le_of_lt_succ (by exact_mod_cast b)⟩


def shellWeight (x : ℝ) : ℝ :=
  if x < 0.34 then 0.03 else if x < 0.42 then 0.06 else if x < 0.66 then 0.12
    else if x < 1.05 then 0.33 else 0.70

private def indicator (x b : ℝ) : ℝ := if x < b then 1 else 0

private theorem shell_reciprocal (x : ℝ) :
    1 / shellWeight x = 1 / 0.7 + indicator x 0.34 * (1 / 0.03 - 1 / 0.06) +
      indicator x 0.42 * (1 / 0.06 - 1 / 0.12) + indicator x 0.66 * (1 / 0.12 - 1 / 0.33) +
      indicator x 1.05 * (1 / 0.33 - 1 / 0.7) := by
  unfold shellWeight indicator
  split_ifs <;> norm_num <;> linarith

def dirPrice (t u : ℝ) : ℝ := (115 - 90 * t) / (54 * (1 - t)) * u ^ 2

private theorem direction_square {X : Fin 10 → E4} (hx : ∀ i, ‖X i‖ = 1)
    (e : E4) (he : ‖e‖ = 1) (i j : Fin 10) :
    (inner ℝ e (X i) + inner ℝ e (X j)) ^ 2 ≤ 2 * shiftedDot X i j / 3 := by
  have hb := abs_real_inner_le_norm e (X i + X j)
  rw [he, one_mul, inner_add_right] at hb
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, norm_add_sq_real, hx i, hx j] at hh
  dsimp [shiftedDot]
  linarith only [hh]

private theorem direction_cut {X : Fin 10 → E4} (hx : ∀ i, ‖X i‖ = 1)
    (e : E4) (he : ‖e‖ = 1) (b : ℝ) (hb : b ≤ 1.05) :
    pairSum (fun i j => dirPrice (inner ℝ (X i) (X j)) (inner ℝ e (X i) + inner ℝ e (X j)) *
      indicator (shiftedDot X i j) b) ≤ 2 * (2 * b / 3) * shellCount X b := by
  rw [shellCount_real, ← pairSum_mul_left]
  refine pairSum_le fun i j _ => ?_
  dsimp only [indicator]
  split_ifs with hl
  · simp only [mul_one]
    have hl' := hl
    dsimp only [shiftedDot] at hl'
    have hpos : 0 < 54 * (1 - inner ℝ (X i) (X j)) := by linarith only [hl', hb]
    have hrat : (115 - 90 * inner ℝ (X i) (X j)) / (54 * (1 - inner ℝ (X i) (X j))) ≤ 2 :=
      (div_le_iff₀ hpos).mpr (by linarith only [hl', hb])
    dsimp only [dirPrice]
    linarith only [mul_le_mul_of_nonneg_right hrat (sq_nonneg (inner ℝ e (X i) + inner ℝ e (X j))),
      direction_square hx e he i j, hl]
  · simp

/-- The shell-specific extra directional cost in (2) is strictly below 186. -/
theorem weighted_shell_direction {X : Fin 10 → E4} (hx : ∀ i, ‖X i‖ = 1)
    (e : E4) (he : ‖e‖ = 1) (h1 : shellCount X 0.34 ≤ 5) (h2 : shellCount X 0.42 ≤ 10)
    (h3 : shellCount X 0.66 ≤ 13) (h4 : shellCount X 1.05 ≤ 18) :
    let D i j := dirPrice (inner ℝ (X i) (X j)) (inner ℝ e (X i) + inner ℝ e (X j))
    pairSum (fun i j => D i j / shellWeight (shiftedDot X i j)) <
      1 / 0.7 * pairSum D + 186 := by
  intro D
  let cut b := pairSum (fun i j => D i j * indicator (shiftedDot X i j) b)
  have eqn : pairSum (fun i j => D i j / shellWeight (shiftedDot X i j)) =
      1 / 0.7 * pairSum D + (1 / 0.03 - 1 / 0.06) * cut 0.34 +
      (1 / 0.06 - 1 / 0.12) * cut 0.42 + (1 / 0.12 - 1 / 0.33) * cut 0.66 +
      (1 / 0.33 - 1 / 0.7) * cut 1.05 := by
    dsimp only [cut]
    simp only [← pairSum_mul_left, ← pairSum_add]
    refine pairSum_congr fun i j _ => ?_
    have h := congrArg (D i j * ·) (shell_reciprocal (shiftedDot X i j))
    linear_combination h
  have hcap (b : ℝ) (hb : b ≤ 1.05) : cut b ≤ 2 * (2 * b / 3) * shellCount X b := direction_cut hx e he b hb
  apply eqn.trans_lt
  linarith only [hcap 0.34 (by norm_num), hcap 0.42 (by norm_num), hcap 0.66 (by norm_num),
    hcap 1.05 le_rfl, (show (shellCount X 0.34 : ℝ) ≤ 5 by exact_mod_cast h1),
    (show (shellCount X 0.42 : ℝ) ≤ 10 by exact_mod_cast h2), (show (shellCount X 0.66 : ℝ) ≤ 13 by exact_mod_cast h3),
    (show (shellCount X 1.05 : ℝ) ≤ 18 by exact_mod_cast h4)]


/-- Exact directional sum of squares over the 45 unordered pairs. -/
theorem direction_sum (a : Fin 10 → ℝ) :
    pairSum (fun i j => (a i + a j) ^ 2) = 8 * (∑ i, a i ^ 2) + (∑ i, a i) ^ 2 := by
  have hdiag := sum_all_eq_diag (fun i j => (a i + a j) ^ 2) (fun i j => by rw [add_comm])
  have d : (∑ i, (a i + a i) ^ 2) = 4 * ∑ i, a i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h1 : (∑ i, ∑ j, (a i + a j) ^ 2) = 20 * (∑ i, a i ^ 2) + 2 * (∑ i, a i) ^ 2 := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_mul, Nat.cast_ofNat]
    ring
  linarith only [h1, d, hdiag]

/-- The original directional price has the uniform bound k(t) < 2.75. -/
theorem direction_baseline {X : Fin 10 → E4} (hs : Separated X) (e : E4) :
    let a i := inner ℝ e (X i)
    pairSum (fun i j => dirPrice (inner ℝ (X i) (X j)) (a i + a j)) ≤
      2.75 * (8 * (∑ i, a i ^ 2) + (∑ i, a i) ^ 2) := by
  intro a
  rw [← direction_sum, ← pairSum_mul_left]
  apply pairSum_le
  intro i j hij
  have hu := hs i j hij.ne
  have hrat : (115 - 90 * inner ℝ (X i) (X j)) / (54 * (1 - inner ℝ (X i) (X j))) ≤ 2.75 :=
    (div_le_iff₀ (show 0 < 54 * (1 - inner ℝ (X i) (X j)) by linarith only [hu])).mpr (by linarith only [hu])
  exact mul_le_mul_of_nonneg_right hrat (sq_nonneg _)

private theorem scalar_shell_comparison {μ : ℝ} (hμ : 1.66 ≤ μ) :
    0.62 * (99.6 / (10 * 0.36 ^ 2) + 2.75 / 0.7 * (8 * μ + 1.07) + 186) < (12.5 + μ) ^ 2 := by
  nlinarith only [hμ, sq_nonneg (μ - 1.66)]

/-- In the positive-centroid case, the boosted harmonic inequality with shell weights
pays the full 0.62 C charge strictly. -/
theorem shell_positive_centroid {H JT C μ D : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ JT) (hC : 0 < C)
    (hμ : 1.66 ≤ μ) (hD : 0 ≤ D) (hbound : D ≤ 2.75 / 0.7 * (8 * μ + 1.07) + 186)
    (hboost : 0.36 * (12.5 + μ) * √C ≤ √(99.6 * H) + 0.36 * √(D * JT)) :
    0.62 * C < 10 * H + JT := by
  let A : ℝ := 99.6 / (10 * 0.36 ^ 2)
  have hA : 0 ≤ A := by norm_num [A]
  have hu : 0 ≤ 10 * H := mul_nonneg (by norm_num) hH
  have hba : 0.36 * (√A * √(10 * H)) = √(99.6 * H) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hu, Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 99.6) hH)]
    dsimp [A]
    ring
  rw [← hba, Real.sqrt_mul hD] at hboost
  have hweak : (12.5 + μ) * √C ≤ √A * √(10 * H) + √D * √JT := by linarith only [hboost]
  have hsq := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 12.5 + μ by linarith) (Real.sqrt_nonneg _)) hweak 2
  have hcs : (√A * √(10 * H) + √D * √JT) ^ 2 ≤
      ((√A) ^ 2 + (√D) ^ 2) * ((√(10 * H)) ^ 2 + (√JT) ^ 2) := by
    nlinarith only [sq_nonneg (√A * √JT - √D * √(10 * H))]
  have hpay := hsq.trans hcs
  rw [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hA, Real.sq_sqrt hD,
    Real.sq_sqrt hu, Real.sq_sqrt hJ] at hpay
  by_contra! h
  have hcoeff : 0.62 * (A + D) < (12.5 + μ) ^ 2 := by
    dsimp [A]
    linarith only [scalar_shell_comparison hμ, hbound]
  nlinarith only [mul_lt_mul_of_pos_right hcoeff hC, mul_le_mul_of_nonneg_left h (add_nonneg hA hD), hpay]

end Riesz10S3.Middle