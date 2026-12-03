import RieszProof.MiddleCores
import RieszProof.Endpoint

/-! Quantitative reduction from the harmonic Petersen penalty to the
squared distance from the two contacts in the Riesz argument. -/

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP

private theorem signed_contact {e : ℝ} (he : e ≤ 5 / 12)
    (h : e ^ 2 * (5 / 6 - e) ^ 2 ≤ 0.0004) :
    |e| ≤ 0.026 ∧ 0.651 * e ^ 2 ≤ e ^ 2 * (5 / 6 - e) ^ 2 := by
  have step (u : ℝ) (hu : e ≤ u) (hu' : u ≤ 5 / 6) :
      (5 / 6 - u) ^ 2 ≤ (5 / 6 - e) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 5 / 6 - e + (5 / 6 - u) by linarith only [hu, hu'])]
  have improve (u b : ℝ) (hu : e ≤ u) (hu' : u < 5 / 6) (hb : 0 ≤ b)
      (hc : 0.0004 ≤ b ^ 2 * (5 / 6 - u) ^ 2) : |e| ≤ b := by
    apply abs_le_of_sq_le_sq _ hb
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (step u hu hu'.le) (sq_nonneg e)).trans
      (h.trans hc)) (sq_pos_of_pos (sub_pos.mpr hu'))
  have e48 := improve (5 / 12) 0.048 he (by norm_num) (by norm_num) (by norm_num)
  have e26 := improve 0.048 0.026 (abs_le.mp e48).2 (by norm_num) (by norm_num) (by norm_num)
  have hfactor : 0.651 ≤ (5 / 6 - e) ^ 2 := by linarith only [step 0.026 (abs_le.mp e26).2 (by norm_num)]
  exact ⟨e26, by nlinarith only [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hfactor)]⟩

/-- The total penalty bounds each squared error from the nearer of the two contacts. -/
theorem contact_pair {X : Fin 10 → E4} {i j : Fin 10} (hij : i ≠ j)
    (h : qP (inner ℝ (X i) (X j)) ≤ 0.0004) :
    |roundError X i j| ≤ 0.026 ∧ 0.651 * roundError X i j ^ 2 ≤ qP (inner ℝ (X i) (X j)) := by
  let t := inner ℝ (X i) (X j)
  by_cases hb : t < -1 / 4
  · have he : edgeR X i j = true := decide_eq_true ⟨hij, hb⟩
    have hval : roundError X i j = t + 2 / 3 := by
      unfold roundError tst
      rw [dl_ne hij, ind_true he]
      dsimp [t]
      ring
    have hp : qP t = (t + 2 / 3) ^ 2 * (5 / 6 - (t + 2 / 3)) ^ 2 := by unfold qP; ring
    rw [hval, hp]
    exact signed_contact (by linarith) (hp ▸ h)
  · have he : ¬edgeR X i j = true := fun he => hb ((of_decide_eq_true he).2)
    have hval : roundError X i j = -(1 / 6 - t) := by
      unfold roundError tst
      rw [dl_ne hij, ind_false he]
      dsimp [t]
      ring
    have hp : qP t = (1 / 6 - t) ^ 2 * (5 / 6 - (1 / 6 - t)) ^ 2 := by unfold qP; ring
    rw [hval, abs_neg, neg_sq, hp]
    exact signed_contact (by linarith) (hp ▸ h)

/-- For U₀ ≤ .0004 the unordered squared rounding error is below .000615,
and every individual rounding error has magnitude at most .026. -/
theorem p_small_distance {X : Fin 10 → E4}
    (hU : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 0.0004) :
    pairSum (fun i j => roundError X i j ^ 2) < 0.000615 ∧
      ∀ i j, i < j → |roundError X i j| ≤ 0.026 := by
  have hnon (i j : Fin 10) : 0 ≤ qP (inner ℝ (X i) (X j)) :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (i j : Fin 10) (hij : i < j) :=
    contact_pair hij.ne (X := X) ((single_le_sum (fun j _ => hnon i j)
      (show j ∈ univ.filter (fun j => i < j) from mem_filter.mpr ⟨mem_univ j, hij⟩)).trans
      ((single_le_sum (s := univ) (fun i _ => sum_nonneg (s := univ.filter (fun j => i < j))
        (fun j _ => hnon i j)) (mem_univ i)).trans hU))
  have hsum := pairSum_le (fun i j hij => (hp i j hij).2)
  rw [pairSum_mul_left] at hsum
  exact ⟨by linarith only [hsum, hU], fun i j hij => (hp i j hij).1⟩



private theorem total_abs_rounding {d : Fin 10 → Fin 10 → ℝ}
    (hZ : pairSum (fun i j => d i j ^ 2) ≤ 0.000615) : pairSum (fun i j => |d i j|) ≤ 0.167 := by
  have hp := pairSum_le (F := fun i j => 0.0074 * |d i j|)
    (G := fun i j => d i j ^ 2 + 0.0037 ^ 2)
    (fun i j _ => by nlinarith only [sq_nonneg (|d i j| - 0.0037), sq_abs (d i j)])
  rw [pairSum_mul_left, pairSum_add, pairSum_const] at hp
  linarith only [hp, hZ]

/-- First- and second-moment identities after rounding and the sum of the two
harmonic supporting tangents. The integer K counts unordered deep pairs. -/
theorem round_moments (t d : Fin 10 → Fin 10 → ℝ) (R : Fin 10 → Fin 10 → Bool)
    (ht : ∀ i j, i < j → t i j = 1 / 6 - 5 / 6 * ind R i j + d i j)
    (hlt : ∀ i j, i < j → t i j < 1) :
    ∃ K : ℕ, (K : ℝ) = pairSum (ind R) ∧
      pairSum t = 15 / 2 - 5 / 6 * K + pairSum d ∧
      pairSum (fun i j => t i j ^ 2) = 5 / 4 + 5 / 12 * K + 1 / 3 * pairSum d -
        5 / 3 * pairSum (fun i j => ind R i j * d i j) + pairSum (fun i j => d i j ^ 2) ∧
      27 - 3 / 10 * K + 18 / 25 * pairSum d - 27 / 50 * pairSum (fun i j => ind R i j * d i j) ≤
        pairSum (fun i j => pot (t i j)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = pairSum (ind R) := by
    refine ⟨∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), if R i j = true then 1 else 0, ?_⟩
    push_cast
    rfl
  have i1 : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j + (18 / 25 - 27 / 50 * ind R i j) * d i j)
      = 27 - 3 / 10 * K + 18 / 25 * pairSum d - 27 / 50 * pairSum (fun i j => ind R i j * d i j) := by
    have e : pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j + (18 / 25 - 27 / 50 * ind R i j) * d i j)
        = pairSum (fun i j => 3 / 5 - 3 / 10 * ind R i j
            + (18 / 25 * d i j - 27 / 50 * (ind R i j * d i j))) :=
      pairSum_congr fun i j _ => by ring
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  have i2 : pairSum t = 15 / 2 - 5 / 6 * K + pairSum d := by
    have e : pairSum t = pairSum (fun i j => 1 / 6 - 5 / 6 * ind R i j + d i j) := pairSum_congr ht
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  have i3 : pairSum (fun i j => t i j ^ 2)
      = 5 / 4 + 5 / 12 * K + 1 / 3 * pairSum d - 5 / 3 * pairSum (fun i j => ind R i j * d i j)
        + pairSum (fun i j => d i j ^ 2) := by
    have e : pairSum (fun i j => t i j ^ 2)
        = pairSum (fun i j => 1 / 36 + 15 / 36 * ind R i j
            + (1 / 3 * d i j - 5 / 3 * (ind R i j * d i j)) + d i j ^ 2) :=
      pairSum_congr fun i j hij => by
        rw [ht i j hij]
        have h2 := ind_mul_self R i j
        linear_combination (25 / 36 : ℝ) * h2
    rw [e]
    simp only [pairSum_add, pairSum_sub, pairSum_mul_left, pairSum_const]
    rw [hK]
    ring
  refine ⟨K, hK, i2, i3, ?_⟩
  rw [← i1]
  refine pairSum_le fun i j hij => ?_
  have hid := ht i j hij
  by_cases he : R i j = true
  · rw [ind_true he] at hid ⊢
    linarith only [hid, pot_tangent_a (hlt i j hij)]
  · rw [ind_false he] at hid ⊢
    linarith only [hid, pot_tangent_b (hlt i j hij)]

private theorem bounded_slope (R : Fin 10 → Fin 10 → Bool) (d : Fin 10 → Fin 10 → ℝ) :
    -0.72 * pairSum (fun i j => |d i j|) ≤ 0.72 * pairSum d -
      0.54 * pairSum (fun i j => ind R i j * d i j) := by
  rw [← pairSum_mul_left, ← pairSum_mul_left, ← pairSum_mul_left, ← pairSum_sub]
  refine pairSum_le fun i j _ => ?_
  by_cases h : R i j = true
  · rw [ind_true h, one_mul]
    linarith only [abs_nonneg (d i j), neg_abs_le (d i j)]
  · rw [ind_false h, zero_mul]
    linarith only [neg_abs_le (d i j)]

/-- The small-error branch of A8: weak competition forces exactly fifteen deep
pairs, improves the frame bound, and identifies the actual rounded graph. -/
theorem p_small_graph {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hs : Separated X) (hU : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 0.0004)
    (hH : energyE X - 45 / 2 < 26 / 157)
    (hweak : energyE X - 45 / 2 < 0.058 * frameError X +
      0.156 * (10 + 2 * pairSum (fun i j => inner ℝ (X i) (X j)))) :
    pairSum (ind (edgeR X)) = 15 ∧ frameError X < 0.00192 ∧
      ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, edgeR X (σ i) (σ j) = gadj petersenCode i j := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  let d := roundError X
  have ht (i j : Fin 10) (hij : i < j) :
      t i j = 1 / 6 - 5 / 6 * ind (edgeR X) i j + d i j := by
    dsimp [d, t, roundError, tst]
    rw [dl_ne hij.ne]
    ring
  have hZ := (p_small_distance hU).1
  have hz : pairSum (fun i j => d i j ^ 2) < 0.000615 := hZ
  obtain ⟨K, hk, h1, h2, h3⟩ := round_moments t d (edgeR X) ht (fun i j hij => (hs i j hij.ne).trans (by norm_num))
  have hsabs := total_abs_rounding hz.le
  have hsd : pairSum d ≤ 0.167 := (pairSum_le (fun i j _ => le_abs_self (d i j))).trans hsabs
  have hsl := bounded_slope (edgeR X) d
  have heng : energyE X = pairSum (fun i j => pot (t i j)) := energyE_eq_pot X hX
  have hdiag (i : Fin 10) : t i i = 1 := by simp [t, real_inner_self_eq_norm_sq, hX i]
  have hsym (i j : Fin 10) : t i j = t j i := real_inner_comm _ _
  have hcen : 0 ≤ 10 + 2 * pairSum t := by
    have c := real_inner_self_nonneg (x := ∑ i, X i)
    rw [sum_inner] at c
    simp only [inner_sum] at c
    have h := sum_all_eq_diag t hsym
    simp only [hdiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
    linarith only [h, c]
  have h15 : K = 15 := by
    have hlo : (14 : ℝ) < K := by linarith only [hsl, hsabs, hH, heng, h3]
    have hhi : (K : ℝ) < 16 := by linarith only [hcen, hsd, h1]
    have a : 14 < K := by exact_mod_cast hlo
    have b : K < 16 := by exact_mod_cast hhi
    omega
  subst K
  have hf : frameError X = 2 * pairSum (fun i j => t i j ^ 2) - 15 := by
    have h := sum_all_eq_diag (fun i j => t i j ^ 2) (fun i j => congrArg (· ^ 2) (hsym i j))
    simp only [hdiag, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat] at h
    have hframe : frameError X = (∑ i, ∑ j, t i j ^ 2) - 25 := frame_eq_pair_squares hX
    linarith only [h, hframe]
  change energyE X - 45 / 2 < 0.058 * frameError X + 0.156 * (10 + 2 * pairSum t) at hweak
  have hf' : frameError X < 0.00192 := by linarith only [h1, h2, h3, heng, hweak, hf, hcen, hz]
  exact ⟨hk.symm, hf', round_cloud hX hZ.le hf'.le⟩


private theorem pair_cauchy (f g : Fin 10 → Fin 10 → ℝ) :
    pairSum (fun i j => f i j * g i j) ^ 2 ≤ pairSum (fun i j => f i j ^ 2) * pairSum (fun i j => g i j ^ 2) := by
  let pairs := (univ : Finset (Fin 10)).sigma (fun i => univ.filter (fun j : Fin 10 => i < j))
  simpa only [pairs, Finset.sum_sigma, pairSum] using
    (sum_mul_sq_le_sq_mul_sq pairs (fun p => f p.1 p.2) (fun p => g p.1 p.2))

private theorem signed_collar {e : ℝ} (he : e ≤ 5 / 12)
    (h : e ^ 2 * (5 / 6 - e) ^ 2 ≤ 0.018 + 1 / 82000) :
    |e| ≤ 0.22 ∧ (5 / 6 - 0.22) ^ 2 * e ^ 2 ≤ e ^ 2 * (5 / 6 - e) ^ 2 := by
  have hprod : |e| * (5 / 6 - e) < 0.22 * (5 / 6 - 0.22) := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (show 0 ≤ (0.22 : ℝ) * (5 / 6 - 0.22) by norm_num) hn 2
    rw [mul_pow _ _ 2, mul_pow _ _ 2, sq_abs] at hh
    linarith only [hh, h]
  have hu : |e| ≤ 0.22 := by
    by_contra! hh
    rcases le_or_gt 0 e with epos | eneg
    · rw [abs_of_nonneg epos] at hh hprod
      nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hh.le)
        (show 0 ≤ 5 / 6 - e - 0.22 by linarith only [he])]
    · rw [abs_of_neg eneg] at hh hprod
      nlinarith only [hh, hprod, sq_nonneg e]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6 - 0.22)
    (show 5 / 6 - 0.22 ≤ 5 / 6 - e by linarith only [(abs_le.mp hu).2]) 2
  exact ⟨hu, by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg e)]⟩

private theorem collar_pair {X : Fin 10 → E4} {i j : Fin 10} (hij : i ≠ j)
    (h : qP (inner ℝ (X i) (X j)) ≤ 0.018 + 1 / 82000) :
    |roundError X i j| ≤ 0.22 ∧ (5 / 6 - 0.22) ^ 2 * roundError X i j ^ 2 ≤ qP (inner ℝ (X i) (X j)) := by
  let t := inner ℝ (X i) (X j)
  by_cases hb : t < -1 / 4
  · have he : edgeR X i j = true := decide_eq_true ⟨hij, hb⟩
    have hval : roundError X i j = t + 2 / 3 := by
      unfold roundError tst
      rw [dl_ne hij, ind_true he]
      dsimp [t]
      ring
    have hp : qP t = (t + 2 / 3) ^ 2 * (5 / 6 - (t + 2 / 3)) ^ 2 := by unfold qP; ring
    rw [hval, hp]
    exact signed_collar (by linarith) (hp ▸ h)
  · have he : ¬edgeR X i j = true := fun he => hb ((of_decide_eq_true he).2)
    have hval : roundError X i j = -(1 / 6 - t) := by
      unfold roundError tst
      rw [dl_ne hij, ind_false he]
      dsimp [t]
      ring
    have hp : qP t = (1 / 6 - t) ^ 2 * (5 / 6 - (1 / 6 - t)) ^ 2 := by unfold qP; ring
    rw [hval, abs_neg, neg_sq, hp]
    exact signed_collar (by linarith) (hp ▸ h)

private theorem abs_collar_pair {X : Fin 10 → E4} {i j : Fin 10} (hij : i ≠ j)
    (he : |roundError X i j| ≤ 0.0062) :
    0.68 * roundError X i j ^ 2 ≤ qP (inner ℝ (X i) (X j)) := by
  let t := inner ℝ (X i) (X j)
  by_cases hb : t < -1 / 4
  · have hef : edgeR X i j = true := decide_eq_true ⟨hij, hb⟩
    have hval : roundError X i j = t + 2 / 3 := by
      unfold roundError tst
      rw [dl_ne hij, ind_true hef]
      dsimp [t]
      ring
    rw [hval] at he ⊢
    have hfac : 0.68 ≤ (t - 1 / 6) ^ 2 := by nlinarith only [(abs_le.mp he).2, sq_nonneg (t + 2 / 3 - 0.0062)]
    exact (mul_comm (0.68 : ℝ) _).le.trans (mul_le_mul_of_nonneg_left hfac (sq_nonneg _))
  · have hef : ¬edgeR X i j = true := fun hh => hb ((of_decide_eq_true hh).2)
    have hval : roundError X i j = t - 1 / 6 := by
      unfold roundError tst
      rw [dl_ne hij, ind_false hef]
      dsimp [t]
      ring
    rw [hval] at he ⊢
    have hfac : 0.68 ≤ (t + 2 / 3) ^ 2 := by nlinarith only [(abs_le.mp he).1, sq_nonneg (t - 1 / 6 + 0.0062)]
    exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)

private theorem missing_edge_impossible {U Z H F C S V A : ℝ}
    (hZ : Z ≤ 0.048) (hC : 0 ≤ C) (hCu : C ≤ 0.0121)
    (hH : H ≤ 0.000255 * F) (hU : U ≤ 100 * H + 1 / 82000) (hF : 0 ≤ F)
    (hc : C = 2 * S + 5 / 3) (hf : F = 2 * Z + 2 / 3 * S - 10 / 3 * V - 5 / 6)
    (hh : 0.3 + 0.72 * S - 0.54 * V ≤ H)
    (hfar : -(5 / 6) * V ≤ A) (hcs : A ^ 2 ≤ 14 * U) : False := by
  have hfu : F ≤ 0.561 := by linarith only [hZ, hC, hH, hc, hf, hh]
  have hva : 5 / 6 * (0.386 + 0.3 * F) ≤ A := by linarith only [hZ, hCu, hc, hf, hfar]
  have hv := pow_le_pow_left₀ (show 0 ≤ 5 / 6 * (0.386 + 0.3 * F) by linarith only [hF]) hva 2
  nlinarith only [hcs, hU, hH, hv, hfu, sq_nonneg (F - 0.561)]

private theorem far_mean {X : Fin 10 → E4} :
    -(5 / 6) * pairSum (fun i j => ind (edgeR X) i j * roundError X i j) ≤
    pairSum (fun i j => ind (edgeR X) i j *
      ((inner ℝ (X i) (X j) + 2 / 3) * (inner ℝ (X i) (X j) - 1 / 6))) := by
  rw [← pairSum_mul_left]
  refine pairSum_le fun i j hij => ?_
  by_cases h : edgeR X i j = true
  · simp only [ind_true h, one_mul, roundError, tst, dl_ne hij.ne]
    nlinarith only [sq_nonneg (inner ℝ (X i) (X j) + 2 / 3)]
  · simp only [ind_false h, zero_mul, mul_zero, le_rfl]

private theorem far_cauchy {X : Fin 10 → E4} :
    pairSum (fun i j => ind (edgeR X) i j *
      ((inner ℝ (X i) (X j) + 2 / 3) * (inner ℝ (X i) (X j) - 1 / 6))) ^ 2 ≤
      pairSum (ind (edgeR X)) * pairSum (fun i j => qP (inner ℝ (X i) (X j))) := by
  simpa only [qP, mul_pow, sq (ind _ _ _), ind_mul_self] using
    pair_cauchy (ind (edgeR X)) (fun i j => (inner ℝ (X i) (X j) + 2 / 3) * (inner ℝ (X i) (X j) - 1 / 6))

/-- In the small harmonic collar, stationarity, the Q-independent P-core
penalty and the tangent inequalities put the rounded cloud in the local P ball. -/
theorem p_collar_round {X : Fin 10 → E4} (hX : ∀ i, ‖X i‖ = 1)
    (hin : InCell 100 ivP X) (hs : Separated X) (hH : energyE X - 45 / 2 ≤ 0.00018)
    (hframe : energyE X - 45 / 2 ≤ 0.000255 * frameError X)
    (hCmax : 10 + 2 * pairSum (fun i j => inner ℝ (X i) (X j)) ≤ 0.0121) :
    pairSum (fun i j => roundError X i j ^ 2) < 0.000020 ∧ frameError X < 0.000041 ∧
      frameError X ≤ 2.01 * pairSum (fun i j => roundError X i j ^ 2) ∧
      ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, edgeR X (σ i) (σ j) = gadj petersenCode i j := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  let d := roundError X
  let R := edgeR X
  let U := pairSum (fun i j => qP (t i j))
  let Z := pairSum (fun i j => d i j ^ 2)
  let C := 10 + 2 * pairSum t
  let H := energyE X - 45 / 2
  let F := frameError X
  let V := pairSum (fun i j => ind R i j * d i j)
  let A := pairSum (fun i j => ind R i j * ((t i j + 2 / 3) * (t i j - 1 / 6)))
  have hcore : U ≤ 100 * H + 1 / 82000 := N10Cert.P.core X hX hin
  have hU : U ≤ 0.018 + 1 / 82000 := by change H ≤ _ at hH; linarith only [hcore, hH]
  have hp (i j : Fin 10) (hij : i < j) := collar_pair (X := X) hij.ne
    ((pairSum_single_le (F := fun i j => qP (t i j)) (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hij).trans hU)
  have hzu : (5 / 6 - 0.22) ^ 2 * Z ≤ U := by
    dsimp only [Z,U,d,t]
    rw [← pairSum_mul_left]
    exact pairSum_le fun i j hij => (hp i j hij).2
  have hz48 : Z ≤ 0.048 := by linarith only [hzu, hU]
  have ht (i j : Fin 10) (hij : i < j) : t i j = 1 / 6 - 5 / 6 * ind R i j + d i j := by
    dsimp [R,d,t,roundError,tst]
    rw [dl_ne hij.ne]
    ring
  obtain ⟨K, hk, h1, h2, h3⟩ := round_moments t d R ht (fun i j hij => (hs i j hij.ne).trans (by norm_num))
  have heng : energyE X = pairSum (fun i j => pot (t i j)) := energyE_eq_pot X hX
  have hdiag (i : Fin 10) : t i i = 1 := by simp [t, real_inner_self_eq_norm_sq, hX i]
  have hsym (i j : Fin 10) : t i j = t j i := real_inner_comm _ _
  have hc0 : 0 ≤ C := by
    have c := real_inner_self_nonneg (x := ∑ i, X i)
    rw [sum_inner] at c
    simp only [inner_sum] at c
    have h := sum_all_eq_diag t hsym
    simp only [hdiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
    dsimp only [C]
    linarith only [h, c]
  have hf : frameError X = 2 * pairSum (fun i j => t i j ^ 2) - 15 := by
    have h := sum_all_eq_diag (fun i j => t i j ^ 2) (fun i j => congrArg (· ^ 2) (hsym i j))
    simp only [hdiag, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
    have hfr : frameError X = (∑ i, ∑ j, t i j ^ 2) - 25 := frame_eq_pair_squares hX
    linarith only [h, hfr]
  have cId : C = 2 * pairSum d + 5 / 3 * (15 - (K : ℝ)) := by dsimp only [C]; linarith only [h1]
  have fId : F = 2 * Z + 2 / 3 * pairSum d - 10 / 3 * V - 5 / 6 * (15 - (K : ℝ)) := by
    dsimp only [F, V, Z]; linarith only [hf, h2]
  have tId : 0.3 * (15 - (K : ℝ)) + 0.72 * pairSum d - 0.54 * V ≤ H := by
    dsimp only [H, V]; linarith only [heng, h3]
  have hCs : C ≤ 0.0121 := hCmax
  have hHs : H ≤ 0.000255 * F := hframe
  have sd : -(1.48 : ℝ) ≤ pairSum d := by
    have c := pair_cauchy (fun _ _ => 1) d
    simp only [one_mul, one_pow, pairSum_const, mul_one] at c
    change _ ≤ 45 * Z at c
    nlinarith only [c, hz48, sq_nonneg (pairSum d + 1.48)]
  have h14 : 14 ≤ K := by
    have hr : (13 : ℝ) < K := by linarith only [cId, sd, hCs]
    have hn : 13 < K := by exact_mod_cast hr
    omega
  have h15 : 15 ≤ K := by
    by_contra! hn
    have ek : K = 14 := by omega
    have hfar : -(5 / 6) * V ≤ A := far_mean
    have hcs : A ^ 2 ≤ pairSum (ind R) * U := far_cauchy
    rw [← hk, ek] at hcs
    rw [ek] at cId fId tId
    exact missing_edge_impossible (S := pairSum d) hz48 hc0 hCs hHs hcore (fro_nonneg _)
      (by linarith only [cId]) (by linarith only [fId]) (by linarith only [tId]) hfar (by exact_mod_cast hcs)
  have hr15 : (15 : ℝ) ≤ K := by exact_mod_cast h15
  have hFx : 0.162 * F + 0.306 * C ≤ H + 0.324 * Z := by linarith only [cId, fId, tId, hr15]
  have hz38 : Z < 0.000038 := by linarith only [hFx, hc0, hHs, hzu, hcore]
  have hzu' : 0.68 * Z ≤ U := by
    dsimp only [Z,U,d,t]
    rw [← pairSum_mul_left]
    refine pairSum_le fun i j hij => abs_collar_pair hij.ne (abs_le_of_sq_le_sq ?_ (by norm_num))
    exact (pairSum_single_le (F := fun i j => roundError X i j ^ 2) (fun i j _ => sq_nonneg _) hij).trans
      (hz38.le.trans (by norm_num))
  have hz20 : Z < 0.000020 := by linarith only [hFx, hc0, hHs, hzu', hcore]
  have hf41 : F < 0.000041 := by linarith only [hFx, hc0, hHs, hz20]
  have hFn : 0 ≤ F := fro_nonneg _
  have hr : F ≤ 2.01 * Z := by linarith only [hFx, hc0, hHs, hFn]
  exact ⟨hz20, hf41, hr, round_cloud hX (by change Z ≤ _; linarith only [hz20]) (by change F ≤ _; linarith only [hf41])⟩

theorem relabeled_gram_error (x : Fin 10 → E4) (σ : Equiv.Perm (Fin 10))
    (hσ : ∀ i j : Fin 10, edgeR x (σ i) (σ j) = gadj petersenCode i j) :
    pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2) =
      pairSum (fun i j => roundError x i j ^ 2) := by
  have hsymm (i j : Fin 10) : edgeR x i j = edgeR x j i := by
    simp only [edgeR, ne_comm (a := i) (b := j), real_inner_comm (x i) (x j)]
  have hterm : pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - ((gP i j : ℚ) : ℝ)) ^ 2)
      = pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - tst (edgeR x) (σ i) (σ j)) ^ 2) := by
    refine pairSum_congr fun i j hij => ?_
    have hne : i ≠ j := ne_of_lt hij
    have hne' : σ i ≠ σ j := fun h => hne (σ.injective h)
    have e : ((gP i j : ℚ) : ℝ) = tst (edgeR x) (σ i) (σ j) := by
      unfold tst gP ind
      rw [dl_ne hne', if_neg hne, hσ i j]
      by_cases hg : gadj petersenCode i j = true
      · rw [if_pos hg, if_pos hg]
        norm_num
      · rw [if_neg hg, if_neg hg]
        norm_num
    rw [e]
  have hperm : pairSum (fun i j => (inner ℝ (x (σ i)) (x (σ j)) - tst (edgeR x) (σ i) (σ j)) ^ 2)
      = pairSum (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2) :=
    pairSum_perm (fun i j => (inner ℝ (x i) (x j) - tst (edgeR x) i j) ^ 2)
      (fun i j => by rw [tst_symm hsymm i j, real_inner_comm (x i) (x j)]) σ
  exact hterm.trans hperm

def collarWeight (t : ℝ) : ℝ := 54 * qP t / (5 * (1 - t) * (23 - 18 * t))

private theorem collarWeight_le {t : ℝ} (h : t < 0.57) : collarWeight t ≤ 2 * qP t := by
  have hd : 27 ≤ 5 * (1 - t) * (23 - 18 * t) := by
    nlinarith only [h, sq_nonneg (t - 0.57)]
  apply (div_le_iff₀ (show 0 < 5 * (1 - t) * (23 - 18 * t) by linarith only [hd])).mpr
  nlinarith only [mul_nonneg (show 0 ≤ qP t from mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hd)]

/-- In the P core of A9, the stationary centroid and frame budgets imply Petersen congruence.
The local harmonic quadratic form and the endpoint equality cases are kernel-checked imports. -/
theorem p_collar_congruent {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell 100 ivP X) (hs : Separated X) (hH : energyE X - 45 / 2 ≤ 0.00018)
    (hframe : energyE X - 45 / 2 ≤ 0.000255 * frameError X)
    (hcentroid : 10 + 2 * pairSum (fun i j => inner ℝ (X i) (X j)) ≤
      pairSum (fun i j => collarWeight (inner ℝ (X i) (X j))) / 3) : Congruent X P := by
  let Z := pairSum (fun i j => roundError X i j ^ 2)
  have h2 := pairSum_le (fun i j hij => collarWeight_le (t := inner ℝ (X i) (X j)) (by linarith only [hs i j hij.ne]))
  rw [pairSum_mul_left] at h2
  have hu : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 100 * (energyE X - 45 / 2) + 1 / 82000 :=
    N10Cert.P.core X hX.1 hin
  obtain ⟨hz, _, hF, σ, hσ⟩ := p_collar_round hX.1 hin hs hH hframe (by linarith only [hu, hcentroid, h2, hH])
  have hre := relabeled_gram_error X σ hσ
  have hy : ∀ i, ‖(X ∘ σ) i‖ = 1 := fun i => hX.1 (σ i)
  have hsmall := hre.le.trans (hz.le.trans (by norm_num : (0.000020 : ℝ) ≤ 1 / 45000))
  have hlocal := local_P N10Cert.nonnegP (X ∘ σ) hy hsmall
  change 45 / 2 + 1 / 200 * pairSum (fun i j => (inner ℝ (X (σ i)) (X (σ j)) -
    ((gP i j : ℚ) : ℝ)) ^ 2) ≤ energyE (X ∘ σ) at hlocal
  rw [energyE_comp_perm, hre] at hlocal
  have hn : 0 ≤ Z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h0 : energyE X = 45 / 2 := by linarith only [hlocal, hF, hframe, hn]
  apply congruent_P_of_harmonic_no_orthogonal hX ((energy_two_eq_harmonic X).trans h0)
  have nozero (i j : Fin 10) (hij : i < j) : inner ℝ (X i) (X j) ≠ 0 := by
    intro h
    have hsingle := pairSum_single_le (F := fun i j => roundError X i j ^ 2) (fun i j _ => sq_nonneg _) hij
    have hv : roundError X i j = -1 / 6 := by norm_num [roundError, tst, dl, ind, edgeR, hij.ne, h]
    rw [hv] at hsingle
    linarith only [hz, hsingle]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact nozero i j h
  rw [real_inner_comm]
  exact nozero j i h

end Riesz10S3.Middle