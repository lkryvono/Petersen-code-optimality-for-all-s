import RieszProof.TriangleInnerData
import Mathlib.Tactic.NormNum

namespace Riesz10S3.Triangle.Inner
open Sparse Matrix

noncomputable def quad (a : LocalData) (x y z : ℝ) : ℝ :=
  a.qxx*x^2 + a.qyy*y^2 + a.qzz*z^2 + a.qxy*x*y + a.qxz*x*z + a.qyz*y*z

noncomputable def shifted (a : LocalData) (x y z : ℝ) : ℝ :=
  quad a x y z + value a.remainder x y z

private theorem paid (r : Fin 4) (p : Fin 3) (x y z : ℝ) :
    (data r p).price*(x^2+y^2+z^2) ≤ quad (data r p) x y z := by
  have h := (positive r p).posSemidef.dotProduct_mulVec_nonneg ![x,y,z]
  simp [dotProduct, mulVec, matrix, Matrix.map, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  unfold quad
  linarith

/-- Nonnegativity of the exact Taylor expansion on the whole closed contact cube. -/
theorem shifted_nonneg (r : Fin 4) (p : Fin 3) (x y z : ℝ)
    (hx : |x| ≤ (1/2048 : ℝ)) (hy : |y| ≤ (1/2048 : ℝ)) (hz : |z| ≤ (1/2048 : ℝ)) :
    0 ≤ shifted (data r p) x y z := by
  have hd : ∀ t ∈ (data r p).remainder, 2 ≤ degree t := by simpa using degrees r p
  have h := lower_remainder (data r p).remainder (1/2048) x y z hd
    (by simpa using hx) (by simpa using hy) (by simpa using hz)
  have hc : ((remainderCost (1/2048) (data r p).remainder : ℚ) : ℝ) ≤ (data r p).price := by
    exact_mod_cast costs r p
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ x^2+y^2+z^2 by positivity)
  unfold shifted
  linarith [paid r p x y z]

end Riesz10S3.Triangle.Inner
