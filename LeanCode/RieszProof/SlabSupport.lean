import RieszProof.SlabWeak
import RieszProof.SlabTriangle

noncomputable section
namespace Riesz10S3.Slabs
open Finset Moments ScalarBivar CellCert.SlabRects

structure CapRectangles (y : ℝ) : Prop where
  debit : ∀ x : ℝ, 0 ≤ x → x ≤ 4.71 → 0 < eval s0 y x
  smallDebit : y ≤ 0.30 → ∀ x : ℝ, 0.30 ≤ x → x ≤ 4.71 → 0 < eval s2AllSmall y x
  smallCredit : y ≤ 0.30 → ∀ x : ℝ, 4.455 ≤ x → x ≤ 4.71 → 0 < eval s2HighSmall y x
  largeCredit : 0.30 ≤ y → ∀ x : ℝ, 4.455 ≤ x → x ≤ 4.71 → 0 < eval s2HighLarge y x

theorem innerDot_shifted (X : Cloud) (q : EdgeIndex) : innerDot (shiftedDot X q) = pairDot X q := by
  unfold innerDot shiftedDot pairDot; ring

theorem s0_excluded {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hn : ¬ Congruent X P)
    (h7 : 0 ≤ powerGap 7 X) (hc : S3N10.InCell 1000 (S3N10.ivS (-1000,-950) (-799,570) (-1000,570)) X)
    (test : ∀ x : ℝ, 0 ≤ x → x ≤ 4.71 → 0 < eval s0 y x) : False := by
  have wb := weak_competitor_budget_of_le305 (p:=1+y) (by linarith) (by linarith) hX hw hn
  apply s0_excluded_of_price hX wb.frame (s0_margin hX hc) _ (mixed_weak_drop_seventh hy hy' hX hw hn h7)
  intro q hq
  have r := slab_input_x_range hX wb hq
  simpa only [innerDot_shifted] using (s0_scalar hy hy' r.1 r.2 (test _ r.1 r.2)).le

private theorem credit_impossible {X : Cloud} (hX : IsConfiguration X) {v : EdgeIndex → ℝ}
    (hf : frameDefect X < 0.927) (hv : ∑ q ∈ edges, v q ≤ 0)
    {q : EdgeIndex} (hq : q ∈ edges) {debit credit : ℝ} (hd : 0 ≤ debit)
    (hc : debit * 7.964 < credit)
    (hdebit : ∀ r ∈ edges, -debit*(pairDot X r)^2 ≤ v r) (hcredit : credit ≤ v q) : False := by
  have hn (r : EdgeIndex) (hr : r ∈ edges) : 0 ≤ v r + debit*(pairDot X r)^2 := by
    linarith only [hdebit r hr]
  have hp := single_le_sum hn hq
  rw [sum_add_distrib, ← mul_sum, sum_pairDot_sq hX] at hp
  have hT : (frameDefect X+15)/2 ≤ 7.964 := by linarith
  nlinarith only [hp,hv,hcredit,hc,mul_le_mul_of_nonneg_left hT hd,mul_nonneg hd (sq_nonneg (pairDot X q))]

theorem s2_support {y : ℝ} (hy : 0.14 ≤ y) (hy' : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hn : ¬ Congruent X P)
    (h7 : 0 ≤ powerGap 7 X) (hc : S2Cell X) (test : CapRectangles y) :
    ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) < 0.485 := by
  have wb := weak_competitor_budget_of_le305 (p:=1+y) (by linarith) (by linarith) hX hw hn
  have mix := mixed_weak_drop_seventh (by linarith : 0.005 ≤ y) hy' hX hw hn h7
  have hH : 0 ≤ harmonicGap X := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hv : (∑ r ∈ edges, normalized y (shiftedDot X r)) ≤ 0 := by linarith
  have hxmin (r : EdgeIndex) (hr : r ∈ edges) : 0.30 ≤ shiftedDot X r := by
    have ht := (hc r.1 r.2 (mem_Ioi.mp (mem_sigma.mp hr).2).ne).1
    have he : (S3N10.ivS (-90,-86) (-90,57) (-90,57) r.1 r.2).1 = -90 := by
      unfold S3N10.ivS; split_ifs <;> rfl
    rw [he] at ht
    unfold shiftedDot
    norm_num at ht; linarith
  intro i j hij
  by_contra! hhigh
  let q : EdgeIndex := ⟨i,j⟩
  have hq : q ∈ edges := mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr hij⟩
  have hxl : 4.455 ≤ shiftedDot X q := by dsimp [shiftedDot,q]; linarith
  have hxu := (slab_input_x_range hX wb hq).2
  rcases le_total y 0.30 with hsmall | hlarge
  · apply credit_impossible hX wb.frame hv hq (debit := 0.004*y) (credit := 0.033*y)
      (by linarith) (by linarith)
    · intro r hr
      have hi := (slab_input_x_range hX wb hr).2
      simpa only [innerDot_shifted, neg_mul] using
        (s2_small_debit hy hsmall (hxmin r hr) hi (test.smallDebit hsmall _ (hxmin r hr) hi)).le
    · exact (s2_small_credit hy hsmall hxl hxu (test.smallCredit hsmall _ hxl hxu)).le
  · apply credit_impossible hX wb.frame hv hq (debit := 0.00152) (credit := 0.0122)
      (by norm_num) (by norm_num)
    · intro r hr
      have h := slab_input_x_range hX wb hr
      simpa only [innerDot_shifted] using (s0_scalar (by linarith : 0.005 ≤ y) hy' h.1 h.2 (test.debit _ h.1 h.2)).le
    · exact (s2_large_credit hlarge hy' hxl hxu (test.largeCredit hlarge _ hxl hxu)).le

end Riesz10S3.Slabs

