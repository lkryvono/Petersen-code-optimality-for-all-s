import RieszProof.TriangleResidual
import Mathlib.Tactic.LinearCombination

namespace Riesz10S3.Triangle
open Finset
variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem kernel_swap (k : ℕ) (u v w : K) : kernel k u v w = kernel k v u w := by
  unfold kernel; rw [mul_comm u v, mul_comm (1-u^2) (1-v^2)]

theorem bilinear_swap (r : Fin 4) (k : Fin 5) (u v : K) :
    bilinearNumerator r k u v = bilinearNumerator r k v u := by
  unfold bilinearNumerator
  rw [sum_comm]
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  have h : integerBlock r k j i = integerBlock r k i j := by
    simp only [integerBlock, Petersen.MatrixChecks.upperIndex, min_comm j.val i.val, max_comm j.val i.val]
  rw [h]; ring

private theorem rooted_swap (r : Fin 4) (u v w : K) :
    rootedNumerator r u v w + rootedNumerator r v w u + rootedNumerator r w u v =
    rootedNumerator r v u w + rootedNumerator r u w v + rootedNumerator r w v u := by
  unfold rootedNumerator; simp only [← sum_add_distrib]
  apply sum_congr rfl; intro k hk
  have h (a b c : K) : 8*kernel k a b c * bilinearNumerator r k a b =
      8*kernel k b a c * bilinearNumerator r k b a := by rw [kernel_swap k a b, bilinear_swap r k a b]
  linear_combination h u v w + h v w u + h w u v

theorem residual_swap (r : Fin 4) (u v w : K) : residual r u v w = residual r v u w := by
  unfold residual; rw [rooted_swap r u v w]; ring

theorem feasible_swap (u v w : ℝ) (h : Feasible u v w) : Feasible v u w :=
  ⟨h.2.1,h.1,h.2.2.1,by linarith [h.2.2.2]⟩

theorem feasible_cyclic (u v w : ℝ) (h : Feasible u v w) : Feasible v w u :=
  ⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩

/-- An inequality on the sorted Gram chamber extends to every labeling. -/
theorem of_sorted (r : Fin 4)
    (hs : ∀ u v w : ℝ, Feasible u v w → u ≤ v → v ≤ w → 0 ≤ residual r u v w)
    (u v w : ℝ) (h : Feasible u v w) : 0 ≤ residual r u v w := by
  have rotate (a b c : ℝ) : (0 ≤ residual r b c a) → (0 ≤ residual r a b c) :=
    fun hh => (residual_cyclic r a b c).symm ▸ hh
  have swap (a b c : ℝ) : (0 ≤ residual r b a c) → (0 ≤ residual r a b c) :=
    fun hh => (residual_swap r a b c).symm ▸ hh
  rcases le_total u v with huv | hvu
  · rcases le_total v w with hvw | hwv
    · exact hs _ _ _ h huv hvw
    · rcases le_total w u with hwu | huw
      · exact rotate _ _ _ (rotate _ _ _ (hs _ _ _ (feasible_cyclic _ _ _ (feasible_cyclic _ _ _ h)) hwu huv))
      · exact swap _ _ _ (rotate _ _ _ (hs _ _ _ (feasible_cyclic _ _ _ (feasible_swap _ _ _ h)) huw hwv))
  · rcases le_total u w with huw | hwu
    · exact swap _ _ _ (hs _ _ _ (feasible_swap _ _ _ h) hvu huw)
    · rcases le_total v w with hvw | hwv
      · exact rotate _ _ _ (hs _ _ _ (feasible_cyclic _ _ _ h) hvw hwu)
      · exact rotate _ _ _ (swap _ _ _ (hs _ _ _ (feasible_swap _ _ _ (feasible_cyclic _ _ _ h)) hwv hvu))

end Riesz10S3.Triangle
