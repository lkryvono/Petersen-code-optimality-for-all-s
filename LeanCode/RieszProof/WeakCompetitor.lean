import RieszProof.FirstComparison
import RieszProof.MomentsRatios
import RieszProof.ShellMarks
import RieszProof.FrameVariance
import RieszProof.GramRigidity

noncomputable section
namespace Riesz10S3
open Finset Moments

structure FirstCoefficientBounds (p : ℝ) : Prop where
  a_abs : firstA p < 0.058
  b_abs : firstB p < 0.156
  a_rel : firstA p < 0.329*firstL p
  b_rel : firstB p < 1.175*firstL p

private theorem two_prices_strict {a b a' b' F C : ℝ} (ha : a < a') (hb : b < b')
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hpos : 0 < F+C) : a*F+b*C < a'*F+b'*C := by
  rcases eq_or_lt_of_le hF with hf | hf
  · have hc : 0 < C := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right ha.le hF)
      (mul_lt_mul_of_pos_right hb hc)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right ha hf)
      (mul_le_mul_of_nonneg_right hb.le hC)

private theorem fixed_comparison_fails {A B L H J F C : ℝ}
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hpos : 0 < F+C)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hL : 0 < L)
    (ha : A < 0.058) (hb : B < 0.156)
    (har : A < 0.329*L) (hbr : B < 1.175*L) (hweak : H+L*J ≤ A*F+B*C) :
    H+0.13*J < 0.058*F+0.156*C := by
  by_cases h : 0.13 ≤ L
  · have hs := two_prices_strict ha hb hF hC hpos
    nlinarith only [hs, hweak, mul_nonneg (sub_nonneg.mpr h) hJ]
  · by_contra! hR
    have ha' : 0.13*A < 0.058*L := by linarith only [har,hL]
    have hb' : 0.13*B < 0.156*L := by linarith only [hbr,hL]
    have hs := two_prices_strict ha' hb' hF hC hpos
    nlinarith only [hs, mul_nonneg hL.le (sub_nonneg.mpr hR),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hH, hweak]

theorem petersen_of_zero_harmonic_slacks {X : Cloud} (hX : IsConfiguration X)
    (hH : harmonicGap X = 0) (hJ : harmonicJ X = 0) : Congruent X P := by
  apply congruent_P_of_harmonic_no_orthogonal hX (by unfold harmonicGap at hH; linarith)
  have zero_on_edge (q : EdgeIndex) (hq : q ∈ edges) : inner ℝ (X q.1) (X q.2) ≠ 0 := by
    intro hq₀
    have hnon (r : EdgeIndex) (hr : r ∈ edges) : 0 ≤ j (shiftedDot X r) := by
      have hx := shiftedDot_lt_six hX hr
      have h₁ : 0 < 6-shiftedDot X r := by linarith
      have h₂ : 0 < 41-6*shiftedDot X r := by linarith
      unfold j L; positivity
    have hj : j (shiftedDot X q) ≤ harmonicJ X := single_le_sum hnon hq
    rw [hJ, shiftedDot, hq₀] at hj
    norm_num [j, L] at hj
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact zero_on_edge ⟨i,j⟩ (mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr h⟩)
  · rw [real_inner_comm]
    exact zero_on_edge ⟨j,i⟩ (mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr h⟩)

theorem weak_competitor_fails_R {p : ℝ} (hp : 1 < p) {X : Cloud} (hX : IsConfiguration X)
    (hweak : energy (2*p) X ≤ energy (2*p) P) (hNP : ¬ Congruent X P) (hc : FirstCoefficientBounds p) :
    harmonicGap X + 0.13*harmonicJ X < 0.058*frameDefect X + 0.156*centroidSq X := by
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hJ := harmonicJ_nonneg hX
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hF := frameDefect_nonneg X
  have hD := D_pos hp
  have hL := firstL_pos hp
  have hcost := (first_comparison hp hX).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hweak) (by positivity))
  change harmonicGap X - _ - _ + firstL p * harmonicJ X ≤ 0 at hcost
  rcases eq_or_lt_of_le (add_nonneg hF hC) with hz | hpos
  · have hf : frameDefect X = 0 := by linarith
    have hc₀ : centroidSq X = 0 := by linarith
    simp only [hf, hc₀, mul_zero, sub_zero] at hcost
    have hh : harmonicGap X = 0 := by nlinarith [mul_nonneg hL.le hJ]
    have hj : harmonicJ X = 0 := by
      rcases eq_or_lt_of_le hJ with h | h
      · exact h.symm
      · nlinarith [mul_pos hL h]
    exact (hNP (petersen_of_zero_harmonic_slacks hX hh hj)).elim
  · exact fixed_comparison_fails hF hC hpos hH hJ hL hc.a_abs hc.b_abs hc.a_rel hc.b_rel (by linarith)

structure WeakBounds (X : Cloud) : Prop where
  failure : harmonicGap X + 0.13*harmonicJ X < 0.058*frameDefect X + 0.156*centroidSq X
  cap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) < 0.57
  budget : 0.157*centroidSq X + 0.180*frameDefect X < 1/6
  harmonic : harmonicGap X < 26/157
  slack : harmonicJ X < 1.28
  centroid : centroidSq X < 1.07
  frame : frameDefect X < 0.927
  variance : ∀ e : Point, ‖e‖ = 1 → 1.66 < directionalVariance e X ∧ directionalVariance e X < 3.34

/-- All of the geometric bounds in Blueprint A4. -/
theorem weak_competitor_budget {p : ℝ} (hp : 1 < p) {X : Cloud} (hX : IsConfiguration X)
    (hweak : energy (2*p) X ≤ energy (2*p) P) (hNP : ¬ Congruent X P)
    (hc : FirstCoefficientBounds p) : WeakBounds X := by
  have hf := weak_competitor_fails_R hp hX hweak hNP hc
  have hJ := harmonicJ_nonneg hX
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hF := frameDefect_nonneg X
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  obtain ⟨b,h,j,c,f⟩ := weakBudget hH hJ hC hF hf (harmonic_LP_unmarked hX)
  refine ⟨hf, fun i j hij => ?_,b,h,j,c,f, fun _ he => variance_bounds_of_frame hX.1 f he⟩
  by_contra! hmark
  exact excludeMarked hJ hC hF hf (harmonic_LP_marked hX (q := ⟨i,j⟩)
    (mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hij⟩) hmark)

/-- The four continuous C4 coefficient estimates on the full middle interval. -/
theorem firstCoefficientBounds_of_domain {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05) :
    FirstCoefficientBounds p :=
  ⟨firstA_lt hp hu, firstB_lt hp hu, firstA_lt_firstL hp hu, firstB_lt_firstL hp hu⟩

theorem weak_competitor_budget_of_le305 {p : ℝ} (hp : 1 < p) (hu : p ≤ 3.05)
    {X : Cloud} (hX : IsConfiguration X) (hweak : energy (2*p) X ≤ energy (2*p) P)
    (hNP : ¬ Congruent X P) : WeakBounds X :=
  weak_competitor_budget hp hX hweak hNP (firstCoefficientBounds_of_domain hp hu)

end Riesz10S3

