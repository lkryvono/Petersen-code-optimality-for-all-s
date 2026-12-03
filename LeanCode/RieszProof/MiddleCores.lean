import RieszProof.Middle
import RieszProof.MiddleRounding
import S3N10.Cover
import S3N10.CellP
import S3N10.CellQ
import S3N10.LocalQ
import Certificates.CellP.Bound
import Certificates.CellQ.Bound
import Certificates.Local.Bound

/-! Quantitative use of the original harmonic core certificates on Riesz competitors. -/

noncomputable section
namespace Riesz10S3.Middle

open S3N10 Finset Matrix

abbrev frameError (X : Fin 10 → E4) : ℝ :=
  fro ((coordM X)ᵀ * coordM X - (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))

/-- The frame error is bounded by the squared Gram distance to a tight reference. -/
theorem frame_le_gram {D : LData} (hD : D.Ok) (X : Fin 10 → E4)
    (hX : ∀ i, ‖X i‖ = 1) : frameError X ≤ fro (coordM X * (coordM X)ᵀ - D.Gs) := by
  linarith only [LData.fro_frame hD (coordM X) (coordM_unit X hX),
    LData.zeta_nonneg hD (coordM X)]

theorem frame_eq_pair_squares {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1) :
    frameError X = (∑ i : Fin 10, ∑ j : Fin 10, inner ℝ (X i) (X j) ^ 2) - 25 := by
  have hD := dataP_ok N10Cert.nonnegP
  have hs : (coordM X * (coordM X)ᵀ)ᵀ = coordM X * (coordM X)ᵀ := by simp
  unfold frameError
  rw [LData.fro_frame hD (coordM X) (coordM_unit X hX),
    LData.fro_delta hD (coordM X) (coordM_unit X hX), ← LData.fro_symm _ hs]
  simp only [fro, coordM_gram, add_sub_cancel_right]

def roundError (X : Fin 10 → E4) (i j : Fin 10) : ℝ :=
  inner ℝ (X i) (X j) - CellP.tst (CellP.edgeR X) i j

private theorem edge_symm (X : Fin 10 → E4) (i j : Fin 10) :
    CellP.edgeR X i j = CellP.edgeR X j i := by
  simp only [CellP.edgeR, ne_comm (a := i) (b := j), real_inner_comm (X i) (X j)]

open CellP in
/-- The manuscript's bounds on the unordered rounding error and the frame error
give an actual labeling of the Petersen graph of a ten-point configuration. -/
theorem round_cloud {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hZ : pairSum (fun i j => roundError X i j ^ 2) ≤ 0.000615)
    (hF : frameError X ≤ 0.00192) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, edgeR X (σ i) (σ j) = gadj petersenCode i j := by
  have hsym (i j : Fin 10) : roundError X i j = roundError X j i := by
    simp only [roundError, real_inner_comm (X i) (X j), tst_symm (edge_symm X) i j]
  have hzero (i : Fin 10) : roundError X i i = 0 := by
    norm_num [roundError, tst, dl, ind, edgeR, real_inner_self_eq_norm_sq, hX i]
  have hd := sum_all_eq (fun i j => roundError X i j ^ 2) (fun i j => congrArg (· ^ 2) (hsym i j))
    (fun i => by rw [hzero, zero_pow (by decide)])
  apply rounded_gram_of_frobenius (edgeR X) (edge_symm X) (fun i => by simp [edgeR])
    (fun i j => inner ℝ (X i) (X j)) (roundError X) hsym (fun i j => by simp [roundError])
    (by change _ = 2 * pairSum _ at hd; linarith only [hd, hZ])
  intro i j
  exact abs_le_of_sq_le_sq (by linarith only [frame_bound X hX i j, frame_eq_pair_squares hX, hF])
    (by norm_num)

private theorem q_common_neighbor : ∀ i j : Fin 10, i ≠ j → Nat.blt i 5 = Nat.blt j 5 →
    gadj codeC5C5 i j = false → ∃ k : Fin 10, k ≠ i ∧ k ≠ j ∧
      gadj codeC5C5 k i = true ∧ gadj codeC5C5 k j = true := by
  decide +kernel

theorem q_shallow_inner {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hdeep : DeepIs codeC5C5 X) {i j : Fin 10} (hij : i ≠ j)
    (hsame : Nat.blt i 5 = Nat.blt j 5) (hn : gadj codeC5C5 i j = false) :
    271 / 1250 ≤ inner ℝ (X i) (X j) := by
  obtain ⟨k, hki, hkj, h1, h2⟩ := q_common_neighbor i j hij hsame hn
  exact Cover.inner_ge_of_two_deep (hX k) (hX i) (hX j)
    ((hdeep k i hki).2 h1) ((hdeep k j hkj).2 h2)

private theorem q_penalty_deep {t : ℝ} (ht : t ≤ -39 / 50) :
    (t - -(√5 + 1) / 4) ^ 2 ≤ 125 * ((4 * t ^ 2 + 2 * t - 1) ^ 2 / 2000) := by
  rw [CellQ.quad_factor, mul_pow, mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg (t - -(√5 + 1) / 4))
    (show 0 ≤ (t - (√5 - 1) / 4) ^ 2 - 1 by nlinarith [CellQ.sqrt5_gt])]

private theorem q_penalty_shallow {t : ℝ} (ht : 271 / 1250 ≤ t) :
    (t - (√5 - 1) / 4) ^ 2 ≤ 125 * ((4 * t ^ 2 + 2 * t - 1) ^ 2 / 2000) := by
  rw [CellQ.quad_factor, mul_pow, mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg (t - (√5 - 1) / 4))
    (show 0 ≤ (t - -(√5 + 1) / 4) ^ 2 - 1 by nlinarith [CellQ.sqrt5_gt])]

/-- The per-pair Gram error in the two pentagons is at most 125 times the actual penalty. -/
theorem q_penalty_pair {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1) (hdeep : DeepIs codeC5C5 X)
    {i j : Fin 10} (hij : i ≠ j) :
    (inner ℝ (X i) (X j) - gQc i j) ^ 2 ≤ 125 * penQ i j (inner ℝ (X i) (X j)) := by
  unfold gQc penQ
  by_cases hs : Nat.blt i 5 = Nat.blt j 5
  · rw [if_pos hs, if_neg (CellQ.c5c5_ne i j hij hs), if_pos hs]
    by_cases hm : (i.val + 10 - j.val) % 5 = 1 ∨ (i.val + 10 - j.val) % 5 = 4
    · rw [if_pos hm]
      exact q_penalty_deep ((hdeep i j hij).2 ((CellQ.c5c5_adj i j).2 ⟨hs, hm⟩))
    · rw [if_neg hm]
      exact q_penalty_shallow (q_shallow_inner hX hdeep hij hs
        (Bool.eq_false_iff.mpr (fun h => hm ((CellQ.c5c5_adj i j).1 h).2)))
  · rw [if_neg hs, if_neg hs]
    nlinarith only [sq_nonneg (inner ℝ (X i) (X j))]

theorem q_gram_sum {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1) :
    fro (coordM X * (coordM X)ᵀ - dataQ.Gs) =
      2 * ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (X i) (X j) - gQc i j) ^ 2 := by
  have hD := dataQ_ok N10Cert.nonnegQlo N10Cert.nonnegQhi
  exact fro_gram_sub X hX gQc (fun i j => congrFun (congrFun hD.symm j) i) hD.diag

/-- The Q Gram radius bound A8 holds throughout the Q core. -/
theorem q_gram_radius {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hin : InCell 100 ivQ X) (hdeep : DeepIs codeC5C5 X) :
    fro (coordM X * (coordM X)ᵀ - dataQ.Gs) ≤ 250 * (energyE X - 45 / 2 + 3 / 25000000) := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin 10))) (fun i _ =>
    sum_le_sum (s := univ.filter (fun j => i < j)) (fun j hj =>
      q_penalty_pair hX hdeep (ne_of_lt (mem_filter.mp hj).2)))
  simp only [← mul_sum] at hsum
  linarith only [q_gram_sum hX, hsum, N10Cert.Q.core X hX hin]

/-- In the Q collar, the stationarity budget and the verified local quadratic form
force the full Gram radius to be zero. -/
theorem q_collar_rigid {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hin : InCell 100 ivQ X) (hdeep : DeepIs codeC5C5 X)
    (hbudget : energyE X - 45 / 2 ≤ 0.000255 * frameError X) :
    fro (coordM X * (coordM X)ᵀ - dataQ.Gs) = 0 := by
  have hf := frame_le_gram (dataQ_ok N10Cert.nonnegQlo N10Cert.nonnegQhi) X hX
  have hr := q_collar_radius (q_gram_radius hX hin hdeep) hf hbudget
  have hloc := local_Q N10Cert.nonnegQlo N10Cert.nonnegQhi X hX (by
    linarith only [hr, q_gram_sum hX])
  exact collar_gram_eq_zero (fro_nonneg _) (by linarith only [hloc, q_gram_sum hX]) hf hbudget

open CellP in
/-- A10 on the P core with the larger contact error. The input price is the P row of C6. -/
theorem p_large_excess {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1) (hin : InCell 100 ivP X)
    {v : ℝ → ℝ} {R : ℝ}
    (hU : 0.0004 ≤ pairSum (fun i j => qP (inner ℝ (X i) (X j))))
    (hprice : ∀ t : ℝ, 0.66 ≤ 3 * (1 + t) → 3 * (1 + t) ≤ 4.71 → -0.0096 * qP t ≤ v t)
    (hmixed : energyE X - 45 / 2 + pairSum (fun i j => v (inner ℝ (X i) (X j))) ≤ R) :
    0 < R := by
  apply p_core_strict hU (N10Cert.P.core X hX hin) _ hmixed
  rw [← pairSum_mul_left]
  refine pairSum_le fun i j hij => ?_
  have h := hin i j hij.ne
  norm_num [ivP] at h
  exact hprice _ (by linarith only [h.1]) (by linarith only [h.2])

private def qPriceUnits (i j : Fin 10) : ℤ :=
  if Nat.blt i 5 = Nat.blt j 5 then (if gadj codeC5C5 i j then -420 else 330) else 55

private theorem q_price_total : CellP.pairSum (fun i j => (qPriceUnits i j : ℝ)) = 475 := by
  have h : ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), qPriceUnits i j = 475 := by
    decide +kernel
  simpa [CellP.pairSum] using congrArg (fun n : ℤ => (n : ℝ)) h

open CellP in
/-- A10 on the nonslab Q core with the three pointwise prices of C6.
The two pentagons' deep graph supplies the stricter support for internal shallow pairs. -/
theorem q_middle_excess {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hin : InCell 100 ivQ X) (hdeep : DeepIs codeC5C5 X) (hs : Separated X)
    (hfloor : ∀ i j, i ≠ j → -43 / 50 < inner ℝ (X i) (X j))
    {v : ℝ → ℝ} {R y : ℝ} (hy : 0.005 ≤ y)
    (deep : ∀ t : ℝ, 0.42 ≤ 3 * (1 + t) → 3 * (1 + t) ≤ 0.66 →
      -0.00042 * y ≤ (4 * t ^ 2 + 2 * t - 1) ^ 2 / 2000 + v t)
    (shallow : ∀ t : ℝ, 3.6504 ≤ 3 * (1 + t) → 3 * (1 + t) ≤ 4.71 →
      0.00033 * y ≤ (4 * t ^ 2 + 2 * t - 1) ^ 2 / 2000 + v t)
    (cross : ∀ t : ℝ, 1.98 ≤ 3 * (1 + t) → 3 * (1 + t) ≤ 4.71 →
      0.000055 * y ≤ t ^ 2 / 100 + v t)
    (hmixed : energyE X - 45 / 2 + pairSum (fun i j => v (inner ℝ (X i) (X j))) ≤ R) :
    0 < R := by
  have hpair (i j : Fin 10) (hij : i < j) : y / 1000000 * qPriceUnits i j ≤
      penQ i j (inner ℝ (X i) (X j)) + v (inner ℝ (X i) (X j)) := by
    have hu : 3 * (1 + inner ℝ (X i) (X j)) ≤ 4.71 := by linarith only [hs i j hij.ne]
    by_cases same : Nat.blt i 5 = Nat.blt j 5
    · by_cases edge : gadj codeC5C5 i j = true
      · simp only [qPriceUnits, penQ, same, edge, if_true, Int.cast_neg, Int.cast_ofNat]
        linarith only [deep (inner ℝ (X i) (X j)) (by linarith only [hfloor i j hij.ne])
          (by linarith only [(hdeep i j hij.ne).2 edge])]
      · simp [qPriceUnits, penQ, same, Bool.eq_false_iff.mpr edge]
        have hlow := q_shallow_inner hX hdeep hij.ne same (Bool.eq_false_iff.mpr edge)
        linarith only [shallow (inner ℝ (X i) (X j)) (by linarith only [hlow]) hu]
    · have hlo := (hin i j hij.ne).1
      norm_num [ivQ, same] at hlo
      simp only [qPriceUnits, penQ, same, if_false, Int.cast_ofNat]
      linarith only [cross (inner ℝ (X i) (X j)) (by linarith only [hlo]) hu]
  have htotal := pairSum_le hpair
  rw [pairSum_mul_left, q_price_total, pairSum_add] at htotal
  have hcore := N10Cert.Q.core X hX hin
  change pairSum _ ≤ _ at hcore
  linarith only [hmixed, htotal, hcore, hy]

end Riesz10S3.Middle
