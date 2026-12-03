import RieszProof.CellCertS1Cloud
import RieszProof.SlabWeak
import RieszProof.VerifiedPowers
import RieszProof.CellSlabRegions.S1

namespace Riesz10S3.Slabs
open ScalarBivar CellCert.Slabs
noncomputable section

theorem s1_scalar {y x : ℝ} (yl : 0.005 ≤ y) (yh : y ≤ 1.7)
    (xl : 0.15 ≤ x) (xh : x ≤ 4.71) :
    0 < normalized y x + s1_a y * (3/(2*(6-x))-1/2) +
      s1_e y * ((x^7-(15+30*(7/2:ℝ)^7)/45)/6^7) -
      s1_c y * (2*(x/3-1)+2/9) + (1-s1_a y)*0.00466/45 := by
  have test := CellCert.SlabRects.S1.positive (y := y) (x := x)
    (by norm_num [CellCert.SlabRects.S1.box] at *; exact yl)
    (by norm_num [CellCert.SlabRects.S1.box] at *; exact yh)
    (by norm_num [CellCert.SlabRects.S1.box] at *; exact xl)
    (by norm_num [CellCert.SlabRects.S1.box] at *; exact xh)
  have h := S1.scalar_of_rectangle yl yh xl xh test
  unfold S1.q at h
  linarith only [h]

/-- S1 cannot contain a weak middle-band competitor with a nonnegative seventh-power gap. -/
theorem s1_excluded {X : Cloud} (hX : IsConfiguration X) (hin : InS1 X) {y : ℝ}
    (yl : 0.005 ≤ y) (yh : y ≤ 1.7) (h7 : 0 ≤ Moments.powerGap 7 X)
    (hweak : Moments.harmonicGap X + ∑ q ∈ Moments.edges, normalized y (Moments.shiftedDot X q) ≤ 0) : False := by
  apply s1_excluded_of_scalar hX hin yl yh h7 _ hweak
  intro x xl xh
  have h := s1_scalar yl yh xl xh
  unfold S1.q
  linarith only [h]

/-- An energy competitor outside the Petersen orbit cannot lie in the S1 cell. -/
theorem s1_excluded_verified {y : ℝ} (yl : 0.005 ≤ y) (yh : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hn : ¬ Congruent X P) (hin : InS1 X) : False := by
  have h7 := Moments.powerGap_nonneg hX.1 7 (by decide)
  exact s1_excluded hX hin yl yh h7 (mixed_weak_drop_seventh yl yh hX hw hn h7)

end
end Riesz10S3.Slabs

#print axioms Riesz10S3.Slabs.s1_scalar
#print axioms Riesz10S3.Slabs.s1_excluded_verified