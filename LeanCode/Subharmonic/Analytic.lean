import Subharmonic.Assembly
import Subharmonic.BetaCloud
import Subharmonic.Truncation
import Subharmonic.Cover

/-! Assembly of the analytic proof with the local comparisons as inputs.
This module can be built before generating the subharmonic witnesses. -/
namespace Subharmonic
noncomputable section

/-- The inequalities passed from the local verifications to the analytic proof. -/
structure LocalEstimates : Prop where
  marked : ∀ X : Cloud, UnitCloud X → ¬ Capped X →
    Beta.StrictResolventGap (edgeZ X) (edgeZ Q)
  core : ∀ X : Cloud, UnitCloud X → Capped X → 0 < 55/8 * H X - (E4 X - 49/4) →
    Beta.StrictResolventGap (edgeZ X) (edgeZ Q)
  ordinaryPolynomial : ∀ X : Cloud, UnitCloud X → Capped X → 9/20000 ≤ H X →
    ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 45 * (3*(2/3)^48) <
      delta X (fun v => v + Series.partialSum b v)
  ordinaryFloor : ∀ X : Cloud, UnitCloud X → Capped X → OrdinaryCell X → 9/20000 < H X
  pCore : ∀ X : Cloud, UnitCloud X → S3N10.InCell 100 S3N10.ivP X →
    0 < 55/8 * H X - (E4 X - 49/4)
  qCore : ∀ X : Cloud, UnitCloud X → S3N10.InCell 100 S3N10.ivQ X →
    S3N10.DeepIs S3N10.codeC5C5 X → (∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j)) →
    Capped X → Congruent X Q ∨ 0 < 55/8 * H X - (E4 X - 49/4)

theorem pentagons_of_local_estimates (bounds : LocalEstimates) : PentagonMinimum := by
  refine assemble_minimum (fun s => ⟨admissible_Q s, energy_Q s⟩)
    (fun s _ h => energy_congruent s h) (fun s hl hr X hx hne => ?_)
  by_cases hc : Capped X
  · rcases capped_dispatch hx.1 hc hne bounds.ordinaryFloor bounds.pCore bounds.qCore with ho | hg
    · exact ordinary_strict_of_truncation hl hr hx hc
        (bounds.ordinaryPolynomial X hx.1 hc ho.le _ (by linarith) (by linarith))
    · exact strict_of_resolvents hl hr hx (bounds.core X hx.1 hc hg)
  · exact strict_of_resolvents hl hr hx (bounds.marked X hx.1 hc)

end
end Subharmonic
