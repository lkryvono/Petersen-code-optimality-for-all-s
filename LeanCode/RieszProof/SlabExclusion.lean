import RieszProof.ConformalBounds
import RieszProof.ScalarCertRegionTransfer

noncomputable section
namespace Riesz10S3.Slabs
open Finset Moments

def pairDot (X : Cloud) (q : EdgeIndex) := inner ℝ (X q.1) (X q.2)
def harmonicShare (X : Cloud) (q : EdgeIndex) :=
  dist (X q.1) (X q.2)^(-2:ℝ) - 1/2
def seventhShare (X : Cloud) (q : EdgeIndex) :=
  (shiftedDot X q)^7 - (15 + 30*(7/2:ℝ)^7)/45
def centroidShare (X : Cloud) (q : EdgeIndex) := 2*pairDot X q + 2/9

theorem sum_harmonicShare (X : Cloud) :
    ∑ q ∈ edges, harmonicShare X q = harmonicGap X := by
  simp only [harmonicShare, sum_sub_distrib, sum_const, edges_card, nsmul_eq_mul,
    Nat.cast_ofNat, harmonicGap, energy]
  rw [edges, sum_sigma]
  ring

theorem sum_seventhShare (X : Cloud) :
    ∑ q ∈ edges, seventhShare X q = powerGap 7 X := by
  simp only [seventhShare, sum_sub_distrib, sum_const, edges_card, nsmul_eq_mul,
    Nat.cast_ofNat, powerGap]
  ring

theorem sum_pairDot_sq {X : Cloud} (hX : IsConfiguration X) :
    ∑ q ∈ edges, (pairDot X q)^2 = (frameDefect X+15)/2 := by
  simpa only [edges, sum_sigma, pairDot] using sum_pair_inner_sq hX

theorem sum_centroidShare {X : Cloud} (hX : IsConfiguration X) :
    ∑ q ∈ edges, centroidShare X q = centroidSq X := by
  have ht : (∑ q ∈ edges, pairDot X q) = (centroidSq X-10)/2 := by
    simpa only [edges, sum_sigma, pairDot] using sum_pair_inner hX
  simp only [centroidShare, sum_add_distrib, ← mul_sum, ht, sum_const, edges_card,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The S0 original harmonic margin exceeds the largest possible S0 price debit. -/
theorem s0_excluded_of_price {X : Cloud} (hX : IsConfiguration X) {y : ℝ}
    (hF : frameDefect X < 0.927)
    (hm : (1686695499:ℝ)/137438953472 ≤ harmonicGap X)
    (hprice : ∀ q ∈ edges, -0.00152*(pairDot X q)^2 ≤
      ScalarBivar.normalized y (shiftedDot X q))
    (hweak : harmonicGap X + ∑ q ∈ edges, ScalarBivar.normalized y (shiftedDot X q) ≤ 0) :
    False := by
  have hs := sum_le_sum (s := edges) hprice
  rw [← mul_sum, sum_pairDot_sq hX] at hs
  linarith only [hs, hm, hF, hweak]

/-- The S1 certificate combines harmonic energy, the seventh-power payment and centroid slack. -/
theorem s1_excluded_of_price {X : Cloud} (hX : IsConfiguration X) {y a e c : ℝ}
    (hm : 0.00466 < harmonicGap X) (ha : a < 1) (he : e ≤ 0) (hc : 0 ≤ c)
    (h7 : 0 ≤ powerGap 7 X)
    (hprice : ∀ q ∈ edges,
      0 ≤ ScalarBivar.normalized y (shiftedDot X q) + a*harmonicShare X q +
        e*(seventhShare X q / 6^7) - c*centroidShare X q + (1-a)*0.00466/45)
    (hweak : harmonicGap X + ∑ q ∈ edges, ScalarBivar.normalized y (shiftedDot X q) ≤ 0) :
    False := by
  have hs := sum_nonneg (s := edges) hprice
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,sum_harmonicShare,
    sum_seventhShare,sum_centroidShare hX,sum_const,edges_card,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hp := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hm)
  have hd := mul_nonpos_of_nonpos_of_nonneg he (div_nonneg h7 (by norm_num : (0:ℝ) ≤ 6^7))
  have hcc := mul_nonneg hc (show 0 ≤ centroidSq X from sq_nonneg _)
  nlinarith only [hs,hp,hd,hcc,hweak]

end Riesz10S3.Slabs

