import RieszProof.TriangleSparseData
import RieszProof.TriangleContacts

namespace Riesz10S3.Triangle.Outer
open Sparse N14.Box CAP.Bernstein

private theorem fits_iff {ts : List Term}
    (h : ts.all (fun t => t.i < 11 && t.j < 11 && t.k < 11) = true) :
    ∀ t ∈ ts, t.i<11 ∧ t.j<11 ∧ t.k<11 := by
  simpa [Bool.and_eq_true, and_assoc] using h

theorem target_sparse (r : Fin 4) (x y z : ℝ) : target r x y z = value (terms r) x y z := by
  have h := packed_value (targetP r) (run r).PpM (offsetTerms r)
    (target_slots r) (fits_iff (target_fits r)) x y z
  change pEval (targetP r) (run r).PpM x y z + 3 = _
  rw [h]
  simp [offsetTerms, value, termValue]

noncomputable def center (p a : Fin 3) : ℝ := (contactCoordinate p a : ℝ)

noncomputable def radialSq (p : Fin 3) (u v w : ℝ) : ℝ :=
  (u - center p 0)^2 + (v-center p 1)^2 + (w-center p 2)^2

private theorem ball_sparse (r : Fin 4) (p : Fin 3) (x y z : ℝ) :
    pEval (ballP r) (bpacked p) x y z = value (bterms p) x y z :=
  packed_value (ballP r) (bpacked p) _ (ball_slots p) (fits_iff (balls_fit p)) x y z

private theorem ball_formula (p : Fin 3) (x y z : ℝ) :
    value (bterms p) x y z = (36*2^50) * ((1/2048 : ℝ)^2-radialSq p x y z) := by
  fin_cases p <;> norm_num [bterms, bterms0, bterms1, bterms2, value, termValue, radialSq,
    center, contactCoordinate, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

/-- On sorted feasible triangles outside the three contact balls of radius 1/2048,
the original sparse integer numerator is nonnegative. -/
theorem sparse_nonneg (r : Fin 4) (u v w : ℝ) (h : Feasible u v w) (huv : u ≤ v) (hvw : v ≤ w)
    (outside : ∀ p : Fin 3, (1/2048 : ℝ)^2 ≤ radialSq p u v w) : 0 ≤ value (terms r) u v w := by
  rw [← target_sparse]
  apply certified r u v w h.1 h.2.1 h.2.2.1 huv hvw h.2.2.2
  have each (p : Fin 3) : pEval (ballP r) (bpacked p) u v w ≤ 0 := by
    rw [ball_sparse, ball_formula]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (outside p))
  intro b hb
  change b ∈ [ball0,ball1,ball2] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact each 0
  · exact each 1
  · exact each 2

end Riesz10S3.Triangle.Outer
