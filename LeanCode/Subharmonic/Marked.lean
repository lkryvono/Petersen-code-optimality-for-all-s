import Subharmonic.MarkedAnalytic
import Subharmonic.Edges
import Subharmonic.Reference
import Subharmonic.Moments

/-! A marked edge gives a strict resolvent gap on the seven large-parameter
intervals. The reference shell sums and the positivity of the scalar remainder
are used separately. -/
namespace Subharmonic.Marked
noncomputable section
open Finset

private theorem zSum_edge (X : Cloud) (f : ℝ → ℝ) :
    zSum X f = ∑ e : Edge, f (edgeZ X e) := pairSum_edges _

private theorem reference_eq (f : ℝ → ℝ) : reference f = zSum Q f := by
  rw [zSum_Q]
  unfold reference qMinus qPlus
  ring

private theorem remainder_gap {X : Cloud} (hu : UnitCloud X) {a : ℝ} (r : Row a)
    (ha : 0 < a) (ha' : a < 1) {e : Edge} (he : 3/4 ≤ edgeZ X e) :
    0 < delta X (fun z => remainder r.u r.w (a*z)) := by
  have hi (d : Edge) : a * edgeZ X d < 1 := by
    nlinarith only [ha', mul_nonneg ha.le (sub_nonneg.mpr (edgeZ_bounds hu d).2)]
  have hs : remainder r.u r.w (a * edgeZ X e) ≤ ∑ d : Edge, remainder r.u r.w (a*edgeZ X d) :=
    single_le_sum (fun d _ => remainder_nonneg r (mul_nonneg ha.le (edgeZ_bounds hu d).1) (hi d)) (mem_univ e)
  have hmono := remainder_mono r (mul_le_mul_of_nonneg_right r.lower (by norm_num : (0:ℝ) ≤ 3/4))
    (mul_le_mul_of_nonneg_left he ha.le) (hi e)
  unfold delta
  rw [← reference_eq, zSum_edge]
  exact sub_pos.mpr ((shell_surplus r ha ha').trans_le (hmono.trans hs))

private theorem pair_identity {a : ℝ} (r : Row a) {t : ℝ} (h : 1 - a*t ≠ 0) :
    (a * S r.u r.w 1) * psi a t =
      r.c₀ - S r.u r.w 1 + r.c₁*a*t + (r.c₂*a^2)*t^2 + (r.c₃*a^3)*t^3 +
        a^6*t^6 + remainder r.u r.w (a*t) := by
  unfold psi remainder
  field_simp [h]
  linear_combination r.division (a*t)

/-- The large-parameter resolvent comparison for a physical marked edge. -/
theorem marked_resolvent_strict {X : Cloud} (hu : UnitCloud X)
    (h₁ : 0 ≤ delta X (fun z => z)) (h₂ : 0 ≤ delta X (fun z => z^2))
    (cw : CohnWoo) {a : ℝ} (hl : 13/20 ≤ a) (hr : a < 1)
    {e : Edge} (he : 3/4 ≤ edgeZ X e) : 0 < delta X (psi a) := by
  obtain ⟨r⟩ := certifiedRows hl hr.le
  have ha : 0 < a := by linarith
  have remGap := remainder_gap hu r ha hr he
  have h₃ := cw X hu 3 (by decide) (by decide)
  have h₆ := cw X hu 6 (by decide) (by decide)
  have denom (Y : Cloud) (hY : UnitCloud Y) (d : Edge) : 1-a*edgeZ Y d ≠ 0 := by
    nlinarith only [hr, mul_nonneg ha.le (sub_nonneg.mpr (edgeZ_bounds hY d).2)]
  have zsum_ident (Y : Cloud) (hY : UnitCloud Y) :
      a * S r.u r.w 1 * zSum Y (psi a) =
        (∑ _ : Edge, (r.c₀-S r.u r.w 1)) +
        (r.c₁*a) * zSum Y (fun z => z) + (r.c₂*a^2) * zSum Y (fun z => z^2) +
        (r.c₃*a^3) * zSum Y (fun z => z^3) + a^6 * zSum Y (fun z => z^6) +
        zSum Y (fun z => remainder r.u r.w (a*z)) := by
    simp only [zSum_edge, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => pair_identity r (denom Y hY d))
  have idX := zsum_ident X hu
  have idQ := zsum_ident Q (admissible_Q 0).1
  have ht : 0 < (a * S r.u r.w 1) * delta X (psi a) := by
    have hh := add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg r.coeffs.1 ha.le) h₁)
        (mul_nonneg (mul_nonneg r.coeffs.2.1 (sq_nonneg a)) h₂))
        (mul_nonneg (mul_nonneg r.coeffs.2.2 (pow_nonneg ha.le 3)) h₃))
        (mul_nonneg (pow_nonneg ha.le 6) h₆)) remGap
    unfold delta at hh ⊢
    linarith only [hh, idX, idQ]
  exact pos_of_mul_pos_right ht (mul_nonneg ha.le r.at_one.le)

theorem edge_of_not_capped {X : Cloud} (h : ¬ Capped X) :
    ∃ e : Edge, 3/4 ≤ edgeZ X e := by
  unfold Capped at h
  push_neg at h
  obtain ⟨i, j, hij, hz⟩ := h
  rcases hij.lt_or_gt with lt | gt
  · exact ⟨⟨⟨i,j⟩, mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr lt⟩⟩, hz⟩
  · refine ⟨⟨⟨j,i⟩, mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr gt⟩⟩, ?_⟩
    change 3/4 ≤ (1 + inner ℝ (X j) (X i))/2
    rwa [real_inner_comm]

/-- Every uncapped unit cloud has a strict resolvent gap on the closed-left
large-parameter range, including unit clouds with collisions. -/
theorem uncapped_resolvent_strict (cw : CohnWoo) {X : Cloud} (hu : UnitCloud X)
    (h : ¬ Capped X) {a : ℝ} (hl : 13/20 ≤ a) (hr : a < 1) :
    0 < delta X (psi a) := by
  obtain ⟨e, he⟩ := edge_of_not_capped h
  exact marked_resolvent_strict hu
    (by simpa using moments_one_to_six cw hu 1 (by decide) (by decide))
    (moments_one_to_six cw hu 2 (by decide) (by decide)) cw hl hr he

end
end Subharmonic.Marked
