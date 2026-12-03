import Subharmonic.CWSlack
import Subharmonic.CohnWooDistinct

/-! Binding a symmetric polynomial identity to the Cohn–Woo comparison.
The rooted part is summed over labels. The local part is checked pointwise. -/
noncomputable section
namespace Subharmonic.CWThreePoint

def target (k : ℕ) : Price := fun u v t =>
  (((1+u)/2)^k + ((1+v)/2)^k + ((1+t)/2)^k - 3*(Ordinary.refMean k : ℝ))/8

/-- An exact polynomial identity may be checked independently of the two
positivity proofs. Only the Gram triples of actual unit vectors are needed. -/
theorem moment_of_identity (k : ℕ) (F S : Price) (hp : RootPSD F)
    (hs : ∀ u v t, Physical u v t → 0 ≤ S u v t)
    (identity : ∀ u v t, target k u v t = cyclic F u v t + symmetrize S u v t)
    {X : Cloud} (hu : UnitCloud X) : 0 ≤ delta X (fun z => z^k) :=
  moment_bound k F hp (fun u v t h => (le_add_of_nonneg_right (symmetrize_nonneg hs h)).trans_eq
    (identity u v t).symm) hu

/-- Collect the three independent dual comparisons into the literature input
of the subharmonic theorem. In fact, all three bounds include repeated sites. -/
theorem cohnWoo_of_three_bounds
    (h₄ : ∀ X, UnitCloud X → 0 ≤ delta X (fun z => z^4))
    (h₅ : ∀ X, UnitCloud X → 0 ≤ delta X (fun z => z^5))
    (h₆ : ∀ X, UnitCloud X → 0 ≤ delta X (fun z => z^6)) : CohnWooDistinct := by
  intro X hu _ k hl hr
  obtain rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · exact h₄ X hu
  · exact h₅ X hu
  · exact h₆ X hu

end Subharmonic.CWThreePoint
