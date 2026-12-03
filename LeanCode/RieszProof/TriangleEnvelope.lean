import RieszProof.TrianglePolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Riesz10S3.Triangle.Sparse

def degree (a : Term) := a.i+a.j+a.k

/-- Cost of a monomial after two factors are paid for by the squared displacement. -/
def remainderCost (ρ : ℚ) : List Term → ℚ
  | [] => 0
  | a::ts => |(a.c : ℚ)| * ρ^(degree a-2) + remainderCost ρ ts

private theorem monomial_bound (a : Term) {x y z R : ℝ}
    (hdeg : 2 ≤ degree a) (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    |termValue a x y z| ≤ |(a.c : ℝ)| * R^(degree a-2) * (x^2+y^2+z^2) := by
  let M := max |x| (max |y| |z|)
  have hm : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
  have hmR : M ≤ R := max_le hx (max_le hy hz)
  have hm2 : M^2 ≤ x^2+y^2+z^2 := by
    rcases max_choice |x| (max |y| |z|) with h | h
    · rw [show M = |x| from h, sq_abs]; nlinarith [sq_nonneg y, sq_nonneg z]
    · rcases max_choice |y| |z| with h' | h'
      · rw [show M = |y| from h.trans h', sq_abs]; nlinarith [sq_nonneg x, sq_nonneg z]
      · rw [show M = |z| from h.trans h', sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y]
  have hxyz : |x|^a.i * |y|^a.j * |z|^a.k ≤ M^(degree a) := by
    rw [degree, pow_add, pow_add]
    gcongr
    · exact le_max_left _ _
    · exact (le_max_left |y| |z|).trans (le_max_right _ _)
    · exact (le_max_right |y| |z|).trans (le_max_right _ _)
  have he : M^(degree a) = M^(degree a-2)*M^2 := by rw [← pow_add, Nat.sub_add_cancel hdeg]
  calc
    |termValue a x y z| = |(a.c : ℝ)| * (|x|^a.i * |y|^a.j * |z|^a.k) := by
      simp only [termValue, abs_mul, abs_pow]; ring
    _ ≤ |(a.c : ℝ)| * (M^(degree a-2)*M^2) := mul_le_mul_of_nonneg_left (he ▸ hxyz) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      have hR : 0 ≤ R := hm.trans hmR
      gcongr

/-- A rigorous remainder estimate on a closed cube around a contact point. -/
theorem lower_remainder (ts : List Term) (ρ : ℚ) (x y z : ℝ)
    (hdeg : ∀ a ∈ ts, 2 ≤ degree a) (hx : |x| ≤ (ρ : ℝ)) (hy : |y| ≤ (ρ : ℝ)) (hz : |z| ≤ (ρ : ℝ)) :
    -(remainderCost ρ ts : ℝ)*(x^2+y^2+z^2) ≤ value ts x y z := by
  induction ts with
  | nil => simp [remainderCost, value]
  | cons a as ih =>
    obtain ⟨ha,hrest⟩ := List.forall_mem_cons.mp hdeg
    have h1 := neg_le_of_abs_le (monomial_bound a ha hx hy hz)
    have h2 := ih hrest
    simp only [remainderCost, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast, Rat.cast_pow, value]
    linarith

end Riesz10S3.Triangle.Sparse
