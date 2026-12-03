import RieszProof.ScalarCertSeriesSum

namespace Riesz10S3.ScalarSeries
open Moments

noncomputable section

def fac (y : ℝ) := 5 * (5/6 : ℝ)^y

private theorem ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    b^y * a^(-y) = (b/a)^y := by
  rw [Real.rpow_neg ha.le,Real.div_rpow hb.le ha.le,div_eq_mul_inv]

theorem full_scaled (y x : ℝ) (hx : x < 6) : fac y * full y ((2*x-7)/5) =
    (6-x)*(Moments.f (1+y) x - interp (1+y) x) := by
  have hpos : 0 < 6-x := by linarith
  have harg : 1-arg ((2*x-7)/5) = (6-x)/6 := by unfold arg; ring
  have hquot : (5/6 : ℝ)/((6-x)/6) = 5/(6-x) := by field_simp
  have val : fac y * (1-arg ((2*x-7)/5))^(-y) = (6-x)*Moments.f (1+y) x := by
    rw [fac,harg,mul_assoc,ratio (by positivity) (by norm_num),hquot]
    unfold Moments.f
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    field_simp
  have atA : fac y * (5/6 : ℝ)^(-y) = 5 := by
    rw [fac,mul_assoc,ratio (by norm_num) (by norm_num),div_self (by norm_num),Real.one_rpow,mul_one]
  have atB : fac y * (5/12 : ℝ)^(-y) = 5 * (2:ℝ)^y := by
    rw [fac,mul_assoc,ratio (by norm_num) (by norm_num),show (5/6:ℝ)/(5/12)=2 by norm_num]
  have slope (a : ℝ) (ha : 0 < a) : a^(-(y+1)) = a^(-y)/a := by
    rw [show -(y+1) = -y-1 by ring, Real.rpow_sub ha, Real.rpow_one]
  have atA' : fac y * ((5/12)*y*(5/6:ℝ)^(-(y+1))) = 5*y/2 := by
    rw [slope _ (by norm_num)]
    linarith only [congrArg (y * ·) atA]
  have atB' : fac y * ((5/12)*y*(5/12:ℝ)^(-(y+1))) = y*(5*(2:ℝ)^y) := by
    rw [slope _ (by norm_num)]
    linarith only [congrArg (y * ·) atB]
  rw [full, ← op_scale, val, atA,atB,atA',atB']
  unfold errorOp interp Moments.v D U
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  field_simp [hpos.ne']
  ring

end
end Riesz10S3.ScalarSeries
