import RieszProof.SlabCaps
import RieszProof.WeakCompetitor
import RieszProof.ConformalCentroid
import RieszProof.TailCloud
import RieszProof.CellCertCover

noncomputable section
namespace Riesz10S3.Slabs
open Finset Moments ScalarBivar

theorem slab_coefficients {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) :
    0 < d (1+y) ∧ 0 < h' (1+y) ∧ min 1 (7*y/5)/300000 ≤ lam (1+y)/h' (1+y) := by
  have hb : lam (1+y) = ScalarMiddle.lam y ((2:ℝ)^(1+y)) ∧
      d (1+y) = ScalarMiddle.d y ((2:ℝ)^(1+y)) ∧ h' (1+y) = ScalarMiddle.hp y ((2:ℝ)^(1+y)) := by
    norm_num [Moments.D,Moments.U,Moments.lam,Moments.h,Moments.h',Moments.d,ScalarMiddle.D,ScalarMiddle.U,ScalarMiddle.lam,ScalarMiddle.hp,ScalarMiddle.d]
    exact ⟨by ring,by ring,by ring⟩
  rw [hb.1,hb.2.1,hb.2.2]
  exact (ScalarMiddle.coefficient_bounds hy hy').2

theorem mixed_weak {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) {X : Cloud} (hX : IsConfiguration X)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hn : ¬ Congruent X P) :
    harmonicGap X + (lam (1+y)/h' (1+y)) * powerGap 7 X +
      ∑ q ∈ edges, normalized y (shiftedDot X q) ≤ 0 := by
  have hb := weak_competitor_budget_of_le305 (p:=1+y) (by linarith) (by linarith) hX hw hn
  have hcen := centroid_budget_of_weak_bounds hX (fun i j h => (hb.cap i j h).le)
    hb.harmonic.le hb.centroid.le hb.slack.le (fun u he => (hb.variance u he).2.le)
  have hc := slab_coefficients hy hy'
  exact (middleCloud (1+y) hX hc.1.le hc.2.1 hcen).trans
    (div_nonpos_of_nonpos_of_nonneg (Tail.gap_nonpos_of_weak hX hw) hc.2.1.le)

theorem mixed_weak_drop_seventh {y : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hn : ¬ Congruent X P) (h7 : 0 ≤ powerGap 7 X) :
    harmonicGap X + ∑ q ∈ edges, normalized y (shiftedDot X q) ≤ 0 := by
  have hy₀ : 0 ≤ y := by linarith
  have hLam := (show 0 ≤ min 1 (7*y/5)/300000 by positivity).trans (slab_coefficients hy hy').2.2
  linarith only [mixed_weak hy hy' hX hw hn,mul_nonneg hLam h7]

theorem slab_input_x_range {X : Cloud} (hX : IsConfiguration X) (wb : WeakBounds X)
    {q : EdgeIndex} (hq : q ∈ edges) : 0 ≤ shiftedDot X q ∧ shiftedDot X q ≤ 4.71 := by
  have h := (abs_le.mp (abs_real_inner_le_norm (X q.1) (X q.2))).1
  rw [hX.1,hX.1,mul_one] at h
  have hh := wb.cap q.1 q.2 (mem_Ioi.mp (mem_sigma.mp hq).2)
  unfold shiftedDot; constructor <;> linarith

theorem harmonic_margin_real {X : Cloud} (hX : IsConfiguration X) (c : CellCert.Cell)
    (hn : c ∈ CellCert.noncore) (hcell : S3N10.InCell (CellCert.denominatorFor c) (CellCert.intervalsFor c) X) :
    (CellCert.margin c : ℝ) ≤ harmonicGap X := by
  have h := CellCert.margin_of_inCell c hn X hX.1 hcell
  change _ ≤ Harmonic10S3.E X - 45/2 at h
  simpa only [harmonicGap, energy_two_eq_harmonic] using h

theorem s0_margin {X : Cloud} (hX : IsConfiguration X)
    (hc : S3N10.InCell 1000 (S3N10.ivS (-1000,-950) (-799,570) (-1000,570)) X) :
    (1686695499:ℝ)/137438953472 ≤ harmonicGap X := by
  have h := harmonic_margin_real hX .S0 (by decide) hc
  have hr : CellCert.margin .S0 = (1686695499:ℚ)/137438953472 := by decide +kernel
  rw [hr] at h
  norm_num at h ⊢
  exact h

theorem s1_margin {X : Cloud} (hX : IsConfiguration X)
    (hc : S3N10.InCell 500 (S3N10.ivS (-475,-450) (-436,285) (-475,285)) X) :
    0.00466 < harmonicGap X := by
  have h := harmonic_margin_real hX .S1 (by decide) hc
  have hr : CellCert.margin .S1 = (641863557:ℚ)/137438953472 := by decide +kernel
  rw [hr] at h
  norm_num at h
  linarith

end Riesz10S3.Slabs

