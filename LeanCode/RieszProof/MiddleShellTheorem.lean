import RieszProof.MiddleCollarTheorem
import RieszProof.PolePrices
import RieszProof.ShellTriangle
import RieszProof.ConformalCentroid

/-! The shell comparison on 2.70 ≤ p ≤ 3.05. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP Moments

def JT (X : Cloud) : ℝ := ∑ q ∈ edges, shellWeight (Moments.shiftedDot X q) * j (Moments.shiftedDot X q)
private def unlifted (x : ℝ) := if x < 0.30 then -0.14 else shellWeight x

private theorem shell_weight_pos (x : ℝ) : 0.03 ≤ shellWeight x := by
  unfold shellWeight; split_ifs <;> norm_num

private theorem shifted_nonnegative {X : Cloud} (hX : IsConfiguration X) (i j : Fin 10) :
    0 ≤ shiftedDot X i j := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (X i) (X j))
  rw [hX.1, hX.1, one_mul] at h
  unfold shiftedDot
  linarith

private theorem j_pos {x : ℝ} (hx : x < 6) : 0 ≤ j x := by
  unfold j L
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (by linarith) (by linarith))

private theorem j_at_low {x : ℝ} (hx : 0 ≤ x) (hu : x < 0.30) : j x < 0.022 := by
  unfold j L
  apply (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  have h1 : (x-1)^2 ≤ 1 := by nlinarith only [mul_nonneg hx (show 0 ≤ 2-x by linarith)]
  have h2 : (x-7/2)^2 ≤ 12.25 := by nlinarith only [mul_nonneg hx (show 0 ≤ 7-x by linarith)]
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  nlinarith only [h3,hu,sq_nonneg x]

private theorem margin_low_mark {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) (hs : Separated X)
    (i j : Fin 10) (hij : i ≠ j) (hm : shiftedDot X i j < 0.30) :
    0.0045 < energyE X - 45 / 2 := by
  obtain ⟨σ, hsl | ⟨floor, _⟩⟩ := middle_cover X hx hs
  · rcases hsl.2 with hs0 | hs1 | hs2
    · have hm := CellCert.margin_of_inCell .S0 (by decide +kernel) (X ∘ σ) (fun k => hx _) hs0
      rw [CellCert.margin_minima.2.2.2.2.1, energyE_comp_perm] at hm
      norm_num at hm
      linarith only [hm]
    · have hm := CellCert.margin_of_inCell .S1 (by decide +kernel) (X ∘ σ) (fun k => hx _) hs1
      rw [CellCert.margin_minima.2.2.2.2.2, energyE_comp_perm] at hm
      norm_num at hm
      linarith only [hm]
    · have h := (hs2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)).1
      have constit (a b : ℕ) : (ivS (-90,-86) (-90,57) (-90,57) a b).1 = -90 := by
        unfold ivS; split_ifs <;> rfl
      simp only [constit, Function.comp_apply, Equiv.apply_symm_apply] at h
      norm_num at h
      unfold shiftedDot at hm
      linarith only [h,hm]
  · have h := floor (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    unfold shiftedDot at hm
    linarith only [h,hm]

private theorem lift_cost {X : Cloud} (hX : IsConfiguration X) (hs : Separated X) :
    JT X ≤ ∑ q ∈ edges, j (Moments.shiftedDot X q) * unlifted (Moments.shiftedDot X q) + 5 * harmonicGap X := by
  let x := shiftedDot X
  have hgap : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  change (∑ q ∈ edges, shellWeight (x q.1 q.2) * Moments.j (x q.1 q.2)) ≤
    (∑ q ∈ edges, Moments.j (x q.1 q.2) * unlifted (x q.1 q.2)) + 5*harmonicGap X
  simp only [edges, sum_sigma, ← filter_lt_eq_Ioi]
  change pairSum (fun i j => shellWeight (x i j) * Moments.j (x i j)) ≤
    pairSum (fun i j => Moments.j (x i j) * unlifted (x i j)) + 5 * harmonicGap X
  by_cases hmark : ∃ i j : Fin 10, i < j ∧ x i j < 0.30
  · obtain ⟨a,b,hab,hm⟩ := hmark
    have hH := margin_low_mark hX.1 hs a b hab.ne hm
    rw [energyE_gap] at hH
    have hs' := pairSum_le (fun i j hij => (show shellWeight (x i j) * Moments.j (x i j) -
        Moments.j (x i j) * unlifted (x i j) ≤ 0.00374 * (if x i j < 0.34 then 1 else 0) by
      by_cases hl : x i j < 0.30
      · have ha : x i j < 0.34 := by linarith only [hl]
        have hlow := j_at_low (shifted_nonnegative hX i j) hl
        rw [unlifted, if_pos hl, if_pos ha, shellWeight, if_pos ha]
        linarith only [hlow]
      · rw [unlifted, if_neg hl]
        split_ifs <;> linarith))
    rw [pairSum_sub, pairSum_mul_left] at hs'
    have hcount : pairSum (fun i j => if x i j < 0.34 then (1:ℝ) else 0) ≤ 5 := by
      rw [← shellCount_real]; exact_mod_cast shell_count_034 hX.1 hs
    linarith only [hs',hcount,hH]
  · push_neg at hmark
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hgap))
    exact pairSum_le fun i j hij => by rw [unlifted,if_neg (not_lt.mpr (hmark i j hij)),mul_comm]


/-- A17 after paying for the very low pairs with the strict S0/S1 margins. -/
theorem shell_gap_lower {X : Cloud} (hX : IsConfiguration X) (hs : Separated X)
    {p : ℝ} (hl : 2.70 ≤ p) (hu : p ≤ 3.05) (hseven : 0 ≤ powerGap 7 X) :
    10*harmonicGap X + JT X - 0.62*centroidSq X ≤ gap p X := by
  have hm := mixedCloud p hX
  have hscl := ScalarShell.coefficient_bounds hl hu
  have hh' : 15 < Moments.h p := hscl.2.1
  have hdeq : Moments.d p = ScalarShell.d p := by unfold Moments.d ScalarShell.d ScalarShell.D Moments.D ScalarShell.lam Moments.lam ScalarShell.U Moments.U; ring
  have hd' : Moments.d p < 0.62 := hdeq.trans_lt hscl.2.2.1
  have hc : 0 ≤ centroidSq X := sq_nonneg _
  have hh : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hp := sum_le_sum (s := edges) (fun q hq => PolePrices.shell_price hl hu
    (show 0 ≤ Moments.shiftedDot X q from shifted_nonnegative hX q.1 q.2) (shiftedDot_lt_six hX hq))
  change (∑ q ∈ edges, j (Moments.shiftedDot X q) * unlifted (Moments.shiftedDot X q)) ≤ _ at hp
  nlinarith only [hm, hp, lift_cost hX hs, mul_nonneg (lambda_pos (p := p) (by linarith)).le hseven,
    mul_nonneg (sub_nonneg.mpr hh'.le) hh, mul_nonneg (sub_nonneg.mpr hd'.le) hc]

theorem shell_j_lower {X : Cloud} (hX : IsConfiguration X) : 0.03 * harmonicJ X ≤ JT X := by
  unfold JT harmonicJ
  rw [mul_sum]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (shell_weight_pos _) (j_pos (shiftedDot_lt_six hX hq))

private theorem shell_term_identity {t z : ℝ} (ht : t < 1) :
    (secantRemainder t * z) ^ 2 =
      (shellWeight (3*(1+t)) * j (3*(1+t))) * (dirPrice t z / shellWeight (3*(1+t))) := by
  have hw : 0 < shellWeight (3*(1+t)) := lt_of_lt_of_le (by norm_num) (shell_weight_pos _)
  unfold dirPrice secantRemainder j L
  rw [show 6 - 3*(1+t) = 3*(1-t) by ring, show 41-6*(3*(1+t)) = 23-18*t by ring]
  field_simp [hw.ne', sub_ne_zero.mpr ht.ne', show 23-18*t ≠ 0 by linarith]
  ring_nf
  field_simp [show 23 - t * 18 ≠ 0 by linarith]
  ring

def shellDirectionalSum (X : Cloud) (e : Point) : ℝ :=
  pairSum (fun i j => dirPrice (inner ℝ (X i) (X j)) (inner ℝ e (X i) + inner ℝ e (X j)) /
    shellWeight (shiftedDot X i j))

private theorem weighted_cauchy {X : Cloud} (hX : IsConfiguration X) (hs : Separated X) (e : Point) :
    0 ≤ shellDirectionalSum X e ∧ (directionalSecantRemainder e X)^2 ≤ JT X * shellDirectionalSum X e := by
  let F (q : EdgeIndex) := shellWeight (Moments.shiftedDot X q) * j (Moments.shiftedDot X q)
  let G (q : EdgeIndex) := dirPrice (inner ℝ (X q.1) (X q.2)) (inner ℝ e (X q.1) + inner ℝ e (X q.2)) /
      shellWeight (Moments.shiftedDot X q)
  let r (q : EdgeIndex) := secantRemainder (inner ℝ (X q.1) (X q.2)) * (inner ℝ e (X q.1) + inner ℝ e (X q.2))
  have hG (q : EdgeIndex) (hq : q ∈ edges) : 0 ≤ G q := by
    have cap := hs q.1 q.2 (mem_Ioi.mp (mem_sigma.mp hq).2).ne
    have ht : inner ℝ (X q.1) (X q.2) < 1 := by linarith only [cap]
    exact div_nonneg (mul_nonneg (div_nonneg (by linarith only [cap]) (by linarith only [cap])) (sq_nonneg _))
      (le_trans (by norm_num) (shell_weight_pos _))
  have hF (q : EdgeIndex) (hq : q ∈ edges) : 0 ≤ F q :=
    mul_nonneg (le_trans (by norm_num) (shell_weight_pos _)) (j_pos (shiftedDot_lt_six hX hq))
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := r) (f := F) (g := G) edges hF hG
    (fun q hq => (shell_term_identity (by have cap := hs q.1 q.2 (mem_Ioi.mp (mem_sigma.mp hq).2).ne; linarith)).le)
  have heq : ∑ q ∈ edges, G q = shellDirectionalSum X e := by
    simp only [G, edges, sum_sigma, shellDirectionalSum, pairSum, filter_lt_eq_Ioi, shiftedDot, Moments.shiftedDot]
  refine ⟨heq ▸ sum_nonneg hG, ?_⟩
  rw [heq] at h
  simpa only [r,F,JT,Moments.edges,sum_sigma,directionalSecantRemainder] using h

/-- The shell branch classifies each weak competitor, with only the seven-power comparison
as a polynomial input. -/
theorem shell_minimizer_of_seven {p : ℝ} (hl : 2.70 ≤ p) (hu : p ≤ 3.05)
    {X : Cloud} (hX : IsConfiguration X) (hw : energy (2*p) X ≤ energy (2*p) P)
    (hseven : 0 ≤ powerGap 7 X) : Congruent X P := by
  by_contra hNP
  have hweak := weak_competitor_budget_of_le305 (by linarith : 1 < p) hu hX hw hNP
  have hs := sep_of_weak hweak
  have hgap := shell_gap_lower hX hs hl hu hseven
  have hzero : gap p X ≤ 0 := by
    rw [energy_eq_pair_sum p hX, energy_P] at hw
    rw [show -(2*p)/2 = -p by ring, Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow,
      show (10/3:ℝ)⁻¹ = 3/10 by norm_num, show (5/3:ℝ)⁻¹ = (3/10)*2 by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num)] at hw
    have hscale : 0 < (3/10:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
    unfold gap
    apply nonpos_of_mul_nonpos_right _ hscale
    linarith only [hw]
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hJ := harmonicJ_nonneg hX
  have hjt := shell_j_lower hX
  have hJT : 0 ≤ JT X := by linarith only [hjt,hJ]
  let m := ∑ i, X i
  by_cases hm : m = 0
  · have hz : centroidSq X = 0 := by change ‖m‖^2 = 0; rw [hm]; simp
    exact hNP (petersen_of_zero_harmonic_slacks hX (by linarith only [hgap,hzero,hH,hJT,hz])
      (by linarith only [hgap,hzero,hH,hjt,hJ,hz]))
  let e := ‖m‖⁻¹ • m
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn]
  have hcent : ∑ i, X i = √(centroidSq X) • e := by
    change m = √(‖m‖^2) • (‖m‖⁻¹ • m)
    rw [Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hμ := hweak.variance e he
  have hCpos : 0 < centroidSq X := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have boost := centroid_directional_estimate hX he hcent (fun i j hij => (hweak.cap i j hij).le)
    hweak.harmonic.le hweak.centroid.le hweak.slack.le (fun u hu => (hweak.variance u hu).2.le)
  obtain ⟨hD, hsq⟩ := weighted_cauchy hX hs e
  have hrem : |directionalSecantRemainder e X| ≤ √(shellDirectionalSum X e * JT X) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, mul_comm]
    exact hsq
  have hgeo : pairSum (fun i j => inner ℝ (X i) (X j)^2) < 7.964 := by
    have h := unordered_frame hX.1
    rw [frameError_eq_defect hX] at h
    linarith only [hweak.frame,h]
  have hcounts := shell_count_squares hgeo
  have hprice := weighted_shell_direction hX.1 e he (shell_count_034 hX.1 hs)
    (shell_count_042_of_failed_comparison hX hweak.failure) hcounts.1 hcounts.2
  have hbase := direction_baseline hs e
  have hsume : ∑ i, inner ℝ e (X i) = √(centroidSq X) := by
    simp only [← inner_sum, hcent, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  dsimp only at hbase hprice
  rw [hsume, Real.sq_sqrt hCpos.le] at hbase
  have hDmax : shellDirectionalSum X e ≤ 2.75 / 0.7 * (8*directionalVariance e X+1.07)+186 := by
    unfold shellDirectionalSum directionalVariance
    linarith only [hbase,hprice,hweak.centroid]
  have hstrict := shell_positive_centroid hH hJT hCpos hμ.1.le hD hDmax
    (by linarith only [boost,hrem])
  linarith only [hstrict,hgap,hzero]
end Riesz10S3.Middle