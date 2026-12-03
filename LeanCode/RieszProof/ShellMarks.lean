import RieszProof.RetainedLP

noncomputable section
namespace Riesz10S3
open S3N10 Finset Moments

/-- Exact degree-seven Bernstein identity on the shell's marked interval. -/
private theorem shell_scalar_mark {t : ℝ} (ha : 0.479 ≤ t) (hb : t ≤ 0.57) :
    0 ≤ 1-(2-2*t)*(sepG t+0.06) := by
  have h : 1-(2-2*t)*(sepG t+0.06) =
      (1057914474563579434187221099493/3107260349182177143947264)*(t-0.479)^0*(0.57-t)^7 +
      (2425667355318742152689180193785/665841503396180816560128)*(t-0.479)^1*(0.57-t)^6 +
      (4974846746728415885826538574825/332920751698090408280064)*(t-0.479)^2*(0.57-t)^5 +
      (5327591549189301607495696545625/166460375849045204140032)*(t-0.479)^3*(0.57-t)^4 +
      (3290471077795642276513121121875/83230187924522602070016)*(t-0.479)^4*(0.57-t)^3 +
      (1186353375018474345597643721875/41615093962261301035008)*(t-0.479)^5*(0.57-t)^2 +
      (678948031364240202280578125/60663402277348835328)*(t-0.479)^6*(0.57-t)^1 +
      (135034832298840967355846328125/72826414433957276811264)*(t-0.479)^7*(0.57-t)^0 := by
    unfold sepG U6 CAP.LP.gpoly
    ring
  rw [h]
  have h₁ : 0 ≤ t-0.479 := sub_nonneg.mpr ha
  have h₂ : 0 ≤ 0.57-t := sub_nonneg.mpr hb
  positivity

theorem harmonicLPSlack_shell_mark {X : Cloud} (hX : IsConfiguration X) {q : EdgeIndex}
    (hq : q ∈ edges) (hT : 0.479 ≤ inner ℝ (X q.1) (X q.2)) : 0.06 ≤ harmonicLPSlack X q := by
  by_cases hb : 0.57 ≤ inner ℝ (X q.1) (X q.2)
  · exact (show (0.06:ℝ) ≤ sepChi by norm_num [sepChi]).trans (harmonicLPSlack_mark hX hq hb)
  · exact harmonic_slack_of_scalar hX hq _ (shell_scalar_mark hT (le_of_not_ge hb))

theorem harmonicJ_nonneg {X : Cloud} (hX : IsConfiguration X) : 0 ≤ harmonicJ X := by
  apply sum_nonneg
  intro q hq
  have hx := shiftedDot_lt_six hX hq
  have h₁ : 0 < 6-shiftedDot X q := by linarith
  have h₂ : 0 < 41-6*shiftedDot X q := by linarith
  unfold j L
  positivity

noncomputable def shellLargePairs (X : Cloud) := edges.filter (fun q => 0.479 ≤ inner ℝ (X q.1) (X q.2))

theorem fewer_than_three_large_pairs {X : Cloud} (hX : IsConfiguration X)
    (hR : harmonicGap X + 0.13*harmonicJ X < 0.058*frameDefect X + 0.156*centroidSq X) :
    (shellLargePairs X).card < 3 := by
  by_contra! hc
  have hpay : (shellLargePairs X).card * (0.06:ℝ) ≤ ∑ q ∈ edges, harmonicLPSlack X q := calc
    _ = ∑ _q ∈ shellLargePairs X, (0.06:ℝ) := by simp
    _ ≤ ∑ q ∈ shellLargePairs X, harmonicLPSlack X q := sum_le_sum fun q hq =>
      harmonicLPSlack_shell_mark hX (mem_filter.mp hq).1 (mem_filter.mp hq).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ => harmonicLPSlack_nonneg hX hq)
  have hc' : (3:ℝ) ≤ (shellLargePairs X).card := by exact_mod_cast hc
  have h := harmonic_LP_retained hX
  unfold sepChi at h
  exact excludeMarked (harmonicJ_nonneg hX) (show 0 ≤ centroidSq X from sq_nonneg _) (frameDefect_nonneg X) hR
    (by linarith only [hpay, h, hc'])

end Riesz10S3
