import RieszProof.PolePrices
import RieszProof.ConformalBridge
import RieszProof.FirstComparison
import RieszProof.TailClassification
import RieszProof.VerifiedPowers
import RieszProof.Assembly
import RieszProof.RetainedLP
import RieszProof.FrameVariance

/-! The bridge 61/20 ≤ p ≤ 15/4 in Appendix C.1. -/

noncomputable section
namespace Riesz10S3.Bridge
open Moments Finset

private theorem nonneg_j {x : ℝ} (hx : x < 6) : 0 ≤ j x := by
  unfold j L
  have h : 0 ≤ 41-6*x := by linarith
  positivity

private theorem budget {p : ℝ} (hl : 61/20 ≤ p) (hu : p ≤ 15/4) {X : Cloud}
    (hX : IsConfiguration X) (hweak : energy (2*p) X ≤ energy (2*p) P) :
    harmonicGap X ≤ 0.07*frameDefect X + 0.18*centroidSq X := by
  obtain ⟨hA,hB,_,_,_,_,_⟩ := PolePrices.bridge_bounds hl hu
  have hp : 1 < p := by linarith
  have hJ := Finset.sum_nonneg (fun e he => nonneg_j (shiftedDot_lt_six hX he))
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have comp := (first_comparison hp hX).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hweak)
    (mul_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (3/10 : ℝ)) _) (D_pos hp).le))
  nlinarith only [comp, mul_nonneg (firstL_pos hp).le hJ,
    mul_le_mul_of_nonneg_right hA.le (frameDefect_nonneg X), mul_le_mul_of_nonneg_right hB.le hC]

private theorem conformal_budget {p : ℝ} (hl : 61/20 ≤ p) (hu : p ≤ 15/4) {X : Cloud}
    (hX : IsConfiguration X) (hweak : energy (2*p) X ≤ energy (2*p) P) :
    centroidSq X ≤ 13*harmonicGap X + 0.6*harmonicJ X := by
  have hb := budget hl hu hX hweak
  have hLP := harmonic_LP_unmarked hX
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hF := frameDefect_nonneg X
  have hF' : frameDefect X < 1 := by linarith
  have hC' : centroidSq X < 1.26 := by linarith
  refine bridge_centroid_budget hX ?_ (by linarith) hC'.le ?_
  · intro i j hij
    by_contra! hm
    let q : EdgeIndex := ⟨i,j⟩
    have hq : q ∈ edges := mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hij⟩
    have mr := harmonic_LP_marked hX hq hm.le
    linarith
  · intro u u1
    nlinarith only [variance_frame_bound hX.1 u1, hF', sq_nonneg (directionalVariance u X-3.37)]

private theorem zero_of_orthogonal {X : Cloud} (hX : IsConfiguration X) (hJ : harmonicJ X = 0) :
    ∀ i j : Fin 10, i ≠ j → inner ℝ (X i) (X j) ≠ 0 := by
  have hterm : ∀ e ∈ edges, j (shiftedDot X e) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun e he => nonneg_j (shiftedDot_lt_six hX he))).1 hJ
  have hn {i j : Fin 10} (hij : i<j) : inner ℝ (X i) (X j) ≠ 0 := by
    intro horth
    let q : EdgeIndex := ⟨i,j⟩
    have hq : q ∈ edges := mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hij⟩
    have hz := hterm q hq
    change Moments.j (3*(1+inner ℝ (X i) (X j))) = 0 at hz
    norm_num [horth, Moments.j, L] at hz
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hn h
  · rw [real_inner_comm]; exact hn h

/-- Every minimizer on the bridge lies in the Petersen orbit. -/
theorem petersenAt {p : ℝ} (hl : 61/20 ≤ p) (hu : p ≤ 15/4) : PetersenAt p := by
  intro X hmin
  have hX := hmin.1
  have hweak := hmin.2 P harmonic_endpoint.1
  have hcent := conformal_budget hl hu hX hweak
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr ((harmonic_endpoint.2.2.2 X hX).1)
  have hJ : 0 ≤ harmonicJ X := sum_nonneg (fun _ he => nonneg_j (shiftedDot_lt_six hX he))
  obtain ⟨_,_,_,_,hh,_,hd⟩ := PolePrices.bridge_bounds hl hu
  have hsum := Finset.sum_le_sum (fun e he => PolePrices.bridge_price hl hu
    (show 0 ≤ shiftedDot X e by
      have hn := neg_le_of_abs_le (abs_real_inner_le_norm (X e.1) (X e.2))
      rw [hX.1,hX.1,one_mul] at hn
      unfold shiftedDot; linarith) (shiftedDot_lt_six hX he))
  rw [← sum_mul] at hsum
  have hmix := mixedCloud p hX
  have hgap : 9*harmonicGap X + 0.45*harmonicJ X - 0.65*centroidSq X ≤ gap p X := by
    change harmonicJ X * 0.45 ≤ _ at hsum
    nlinarith only [hmix,hsum,
      mul_nonneg (lambda_pos (show 1<p by linarith)).le (powerGap_nonneg hX.1 7 (by decide)),
      mul_le_mul_of_nonneg_right hh.le hH, mul_le_mul_of_nonneg_right hd.le hC]
  obtain ⟨zH,zJ⟩ := Tail.bridge_equality hH hJ hcent hgap (Tail.gap_nonpos_of_weak hX hweak)
  exact congruent_P_of_harmonic_no_orthogonal hX (sub_eq_zero.mp zH) (zero_of_orthogonal hX zJ)

/-- The sharp Riesz result on the union of the bridge and the unbounded tail. -/
theorem sharp_above {s : ℝ} (hs : 61/10 ≤ s) (X : Cloud) (hX : IsConfiguration X) :
    let M := 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)
    M ≤ energy s X ∧ (energy s X = M ↔ Congruent X P) := by
  by_cases hl : s/2 ≤ 15/4
  · have h := petersenAt (p:=s/2) (by linarith) hl
    have hclass : ∀ X : Cloud, Minimizes s X → Congruent X P := by
      simpa only [PetersenAt, show 2*(s/2)=s by ring] using h
    simpa only [energy_P] using sharp_of_classification (by linarith) hclass X hX
  · exact Tail.sharp_on_tail (by linarith) X hX

#print axioms petersenAt
#print axioms sharp_above
end Riesz10S3.Bridge
