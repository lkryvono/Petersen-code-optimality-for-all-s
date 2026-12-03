import RieszProof.Moments
import RieszProof.ScalarCertTaylor
import CAP.Interval.ExpSound

/-! Rational polynomial enclosures used for the four first-Hermite coefficients. -/
noncomputable section
namespace Riesz10S3.Moments.Ratio

def expSeries (t : ℝ) : ℝ := ∑ i ∈ Finset.range 10, (-t)^i/(i.factorial : ℝ)
def expError (t : ℝ) : ℝ := 2*(t^10/(Nat.factorial 10 : ℝ))
def upperZ (y : ℝ) : ℝ := (expSeries (0.69314718*y) + expError (0.69314718*y))/2
def lowerY (y : ℝ) : ℝ := expSeries (0.470004*y) - expError (0.470004*y)

def Dr (y z : ℝ) : ℝ := (5+y)*z + 2*(1+y)-4
def Ur (y z : ℝ) : ℝ := (4+y)*z + y-2
def Vr (y z : ℝ) : ℝ := (26*(1+y)-68) + (16*(1+y)+68)*z
def N (y : ℝ) : ℝ := y*(1+y)*(2+y)*(3+y)
def absA (y z : ℝ) : ℝ := 125*0.058*Dr y z - 27*Ur y z
def absB (y z : ℝ) : ℝ := 500*0.156*Dr y z - 9*Vr y z
def relA (y z b : ℝ) : ℝ := 0.329*N y*b - 17.28*Ur y z
def relB (y z b : ℝ) : ℝ := 1.175*N y*b - 1.44*Vr y z
def collarA (y z : ℝ) : ℝ := 125*0.051*y*Dr y z - 27*Ur y z

private theorem log_eight_fifths_upper : Real.log (8/5:ℝ) < 0.470004 := by
  have h := CAP.Interval.log_series_upper (t := (3/13 : ℝ)) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem upperZ_bound {y : ℝ} (hy : 0 ≤ y) (hY : y ≤ 2.05) :
    (2:ℝ)^(-(1+y)) ≤ upperZ y := by
  have h := (abs_le.mp (CAP.Interval.exp_tail (n:=10)
    (show 0 ≤ 0.69314718*y by positivity) (by linarith))).2
  have he : Real.exp (-(Real.log 2*y)) ≤ Real.exp (-(0.69314718*y)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [ScalarCert.log_two_enclosure.1]) hy))
  rw [show -(1+y) = -y+(-1) by ring, Real.rpow_add (by norm_num),
    Real.rpow_def_of_pos (by norm_num) (-y), mul_neg, Real.rpow_neg (by norm_num), Real.rpow_one]
  unfold upperZ expSeries expError
  linarith only [he,h]

theorem lowerY_bound {y : ℝ} (hy : 0 ≤ y) (hY : y ≤ 2.05) :
    lowerY y ≤ (5/8:ℝ)^y := by
  have h := (abs_le.mp (CAP.Interval.exp_tail (n:=10) (show 0 ≤ 0.470004*y by positivity)
    (by linarith))).1
  have hlog : -0.470004 ≤ Real.log (5/8:ℝ) := by
    have he := Real.log_inv (8/5:ℝ)
    norm_num at he
    linarith only [he, log_eight_fifths_upper]
  have hexp : Real.exp (-(0.470004*y)) ≤ (5/8:ℝ)^y := by
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right hlog hy
  unfold lowerY expSeries expError
  linarith only [hexp,h]

end Riesz10S3.Moments.Ratio