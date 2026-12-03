import RieszProof.CellCertS1Transfer
import RieszProof.CellCertCover
import RieszProof.SlabExclusion

noncomputable section
namespace Riesz10S3.Slabs
open Finset Moments ScalarBivar CellCert.Slabs

abbrev InS1 (X : Cloud) : Prop :=
  S3N10.InCell 500 (S3N10.ivS (-475,-450) (-436,285) (-475,285)) X

theorem s1_support {X : Cloud} (hin : InS1 X) (q : EdgeIndex) (hq : q ∈ edges) :
    0.15 ≤ shiftedDot X q ∧ shiftedDot X q ≤ 4.71 := by
  have hlt : q.1 < q.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2
  have h := hin q.1 q.2 hlt.ne
  unfold shiftedDot
  unfold S3N10.ivS at h
  split_ifs at h <;> norm_num at h <;> constructor <;> linarith only [h.1,h.2]

theorem s1_harmonic_share {X : Cloud} (hX : IsConfiguration X) (q : EdgeIndex) :
    harmonicShare X q = 3/(2*(6-shiftedDot X q))-1/2 := by
  have hdist : (dist (X q.1) (X q.2))^2 = 2 - 2* inner ℝ (X q.1) (X q.2) := by
    rw [dist_eq_norm, norm_sub_sq_real, hX.1, hX.1]
    ring
  have hx : 2*(6-shiftedDot X q) = 3*(dist (X q.1) (X q.2))^2 := by
    unfold shiftedDot
    linarith only [hdist]
  unfold harmonicShare
  rw [Real.rpow_neg dist_nonneg, Real.rpow_two, hx]
  ring

theorem s1_harmonic_margin {X : Cloud} (hX : IsConfiguration X) (hin : InS1 X) :
    0.00466 < harmonicGap X := by
  have h := CellCert.margin_of_inCell .S1 (by decide +kernel) X hX.1 hin
  have he : S3N10.energyE X = energy 2 X := by
    simp only [S3N10.energyE, energy, Finset.filter_lt_eq_Ioi, dist_eq_norm, Real.rpow_neg (norm_nonneg _),
      Real.rpow_two, one_div]
  rw [he] at h
  have hm : (0.00466:ℝ) < (CellCert.margin .S1 : ℝ) := by
    rw [show CellCert.margin .S1 = (641863557/137438953472 : ℚ) by decide +kernel]
    norm_num
  exact hm.trans_le h

theorem s1_excluded_of_scalar {X : Cloud} (hX : IsConfiguration X) (hin : InS1 X) {y : ℝ}
    (yl : 0.005 ≤ y) (yh : y ≤ 1.7)
    (h7 : 0 ≤ powerGap 7 X)
    (hscalar : ∀ x : ℝ, 0.15 ≤ x → x ≤ 4.71 → 0 < normalized y x + S1.q y x)
    (hweak : harmonicGap X + ∑ q ∈ edges, normalized y (shiftedDot X q) ≤ 0) : False := by
  apply s1_excluded_of_price hX (s1_harmonic_margin hX hin)
    (lt_trans (s1_a_bounds y yl yh).2 (by norm_num : (1/10:ℝ)<1))
    (s1_e_bounds y yl yh).2.le (s1_c_bounds y yl yh).1.le h7 _ hweak
  intro q hq
  obtain ⟨xl,xh⟩ := s1_support hin q hq
  have h := hscalar _ xl xh
  have ht : shiftedDot X q /3 -1 = pairDot X q := by unfold shiftedDot pairDot; ring
  unfold S1.q at h
  rw [ht, ← s1_harmonic_share hX q] at h
  unfold seventhShare centroidShare
  linarith only [h]

end Riesz10S3.Slabs