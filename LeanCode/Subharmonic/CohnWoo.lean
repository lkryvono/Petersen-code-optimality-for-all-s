import Subharmonic.Moments

/-! The orthogonal pentagons saturate the first three spherical harmonic
moment bounds. Only degrees four through six require additional comparisons. -/
namespace Subharmonic
noncomputable section

def CohnWoo456 : Prop :=
  ∀ (X : Cloud), UnitCloud X → ∀ k : ℕ, 4 ≤ k → k ≤ 6 → 0 ≤ delta X (fun v => v^k)

theorem moment_three {X : Cloud} (hX : UnitCloud X) :
    0 ≤ delta X (fun z => z^3) := by
  have iden (z : ℝ) : z^3 = 19/144 + 7/16*((2*z-1)+1/9) +
      9/32*((4*(2*z-1)^2-1)/3+1/9) + 1/16*((2*(2*z-1)^3-(2*z-1))+1/9) := by ring
  have hq : zSum Q (fun z => z^3) = 45 * (19/144) := by
    rw [zSum_Q]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hid : zSum X (fun z => z^3) = 45*(19/144) +
      7/16*zSum X (fun z => (2*z-1)+1/9) +
      9/32*zSum X (fun z => (4*(2*z-1)^2-1)/3+1/9) +
      1/16*zSum X (fun z => (2*(2*z-1)^3-(2*z-1))+1/9) := by
    rw [← pairSum_constant]
    simp only [zSum, pairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => iden (z X i j)
  rw [delta, hq, hid]
  linarith only [cheb1_nonneg hX, cheb2_nonneg hX, cheb3_nonneg hX]

theorem cohnWoo_of_456 (h : CohnWoo456) : CohnWoo := by
  intro X hu k hl hr
  obtain rfl | hk : k = 3 ∨ 4 ≤ k := by omega
  · exact moment_three hu
  · exact h X hu k hk hr

#print axioms cohnWoo_of_456

end
end Subharmonic
