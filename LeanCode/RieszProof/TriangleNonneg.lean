import RieszProof.TriangleBindings0
import RieszProof.TriangleBindings1
import RieszProof.TriangleBindings2
import RieszProof.TriangleBindings3
import RieszProof.TriangleSymmetry

namespace Riesz10S3.Triangle
open Outer Inner Sparse

private noncomputable def numerator : Fin 4 → ℝ → ℝ → ℝ → ℝ :=
  ![polynomial0,polynomial1,polynomial2,polynomial3]

private theorem expansion (r : Fin 4) (u v w : ℝ) :
    numerator r u v w = expansionScale r * residual r u v w := by
  fin_cases r
  · exact expansion0 u v w
  · exact expansion1 u v w
  · exact expansion2 u v w
  · exact expansion3 u v w

private theorem sparse_expansion (r : Fin 4) (u v w : ℝ) :
    value (terms r) u v w = numerator r u v w := by
  fin_cases r
  · exact sparse_bind0 u v w
  · exact sparse_bind1 u v w
  · exact sparse_bind2 u v w
  · exact sparse_bind3 u v w

private theorem translated (r : Fin 4) (p : Fin 3) (x y z : ℝ) :
    shifted (data r p) x y z = 6^10 * numerator r (x+center p 0) (y+center p 1) (z+center p 2) := by
  have c00 : center 0 0 = -2/3 := by norm_num [center, contactCoordinate]
  have c01 : center 0 1 = -2/3 := by norm_num [center, contactCoordinate]
  have c02 : center 0 2 = 1/6 := by norm_num [center, contactCoordinate]
  have c10 : center 1 0 = -2/3 := by norm_num [center, contactCoordinate]
  have c11 : center 1 1 = 1/6 := by norm_num [center, contactCoordinate]
  have c12 : center 1 2 = 1/6 := by norm_num [center, contactCoordinate]
  have c20 : center 2 0 = 1/6 := by norm_num [center, contactCoordinate]
  have c21 : center 2 1 = 1/6 := by norm_num [center, contactCoordinate]
  have c22 : center 2 2 = 1/6 := by norm_num [center, contactCoordinate]
  fin_cases r <;> fin_cases p
  · change shifted data00 x y z = 6^10 * polynomial0 (x+center 0 0) (y+center 0 1) (z+center 0 2)
    rw [c00, c01, c02]
    exact shift_bind00 x y z
  · change shifted data01 x y z = 6^10 * polynomial0 (x+center 1 0) (y+center 1 1) (z+center 1 2)
    rw [c10, c11, c12]
    exact shift_bind01 x y z
  · change shifted data02 x y z = 6^10 * polynomial0 (x+center 2 0) (y+center 2 1) (z+center 2 2)
    rw [c20, c21, c22]
    exact shift_bind02 x y z
  · change shifted data10 x y z = 6^10 * polynomial1 (x+center 0 0) (y+center 0 1) (z+center 0 2)
    rw [c00, c01, c02]
    exact shift_bind10 x y z
  · change shifted data11 x y z = 6^10 * polynomial1 (x+center 1 0) (y+center 1 1) (z+center 1 2)
    rw [c10, c11, c12]
    exact shift_bind11 x y z
  · change shifted data12 x y z = 6^10 * polynomial1 (x+center 2 0) (y+center 2 1) (z+center 2 2)
    rw [c20, c21, c22]
    exact shift_bind12 x y z
  · change shifted data20 x y z = 6^10 * polynomial2 (x+center 0 0) (y+center 0 1) (z+center 0 2)
    rw [c00, c01, c02]
    exact shift_bind20 x y z
  · change shifted data21 x y z = 6^10 * polynomial2 (x+center 1 0) (y+center 1 1) (z+center 1 2)
    rw [c10, c11, c12]
    exact shift_bind21 x y z
  · change shifted data22 x y z = 6^10 * polynomial2 (x+center 2 0) (y+center 2 1) (z+center 2 2)
    rw [c20, c21, c22]
    exact shift_bind22 x y z
  · change shifted data30 x y z = 6^10 * polynomial3 (x+center 0 0) (y+center 0 1) (z+center 0 2)
    rw [c00, c01, c02]
    exact shift_bind30 x y z
  · change shifted data31 x y z = 6^10 * polynomial3 (x+center 1 0) (y+center 1 1) (z+center 1 2)
    rw [c10, c11, c12]
    exact shift_bind31 x y z
  · change shifted data32 x y z = 6^10 * polynomial3 (x+center 2 0) (y+center 2 1) (z+center 2 2)
    rw [c20, c21, c22]
    exact shift_bind32 x y z

private theorem radius_bounds (x y z : ℝ) (h : x^2+y^2+z^2 ≤ (1/2048 : ℝ)^2) :
    |x| ≤ 1/2048 ∧ |y| ≤ 1/2048 ∧ |z| ≤ 1/2048 := by
  refine ⟨?_,?_,?_⟩ <;>
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2048)).mp <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

private theorem sorted_numerator_nonneg (r : Fin 4) (u v w : ℝ)
    (h : Feasible u v w) (huv : u ≤ v) (hvw : v ≤ w) : 0 ≤ numerator r u v w := by
  by_cases outside : ∀ p : Fin 3, (1/2048 : ℝ)^2 ≤ radialSq p u v w
  · rw [← sparse_expansion]
    exact sparse_nonneg r u v w h huv hvw outside
  · push Not at outside
    obtain ⟨p,hp⟩ := outside
    obtain ⟨hx,hy,hz⟩ := radius_bounds _ _ _ (le_of_lt hp)
    have hl := shifted_nonneg r p _ _ _ hx hy hz
    rw [translated,sub_add_cancel,sub_add_cancel,sub_add_cancel] at hl
    exact nonneg_of_mul_nonneg_right hl (by norm_num)

/-- C3. Each of the four stated cyclic residuals is nonnegative on
the entire closed feasible Gram triangle domain. -/
theorem residual_nonneg (r : Fin 4) (u v w : ℝ) (h : Feasible u v w) :
    0 ≤ residual r u v w := by
  apply of_sorted r _ u v w h
  intro a b c hh hab hbc
  have hnum := sorted_numerator_nonneg r a b c hh hab hbc
  rw [expansion] at hnum
  have hs : ∀ i : Fin 4, 0 < expansionScale i := by decide +kernel
  exact nonneg_of_mul_nonneg_right hnum (by exact_mod_cast hs r)

#print axioms residual_nonneg

end Riesz10S3.Triangle
