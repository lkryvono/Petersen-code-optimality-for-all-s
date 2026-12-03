import Subharmonic.OrdinaryCert
import Subharmonic.OrdinaryReference
import Subharmonic.OrdinarySum
import Subharmonic.Moments

noncomputable section
namespace Subharmonic.Ordinary

/-- Section 4. Every capped unit cloud with the stated harmonic excess has
strictly positive sum in each of the 46 degree-45 parameter controls. -/
theorem cloud_modes_pos (cw : CohnWoo) {X : Cloud} (hu : UnitCloud X) (hc : Capped X)
    (hH : 9/20000 ≤ H X) (i : Fin 46) : 0 < zSum X (value (objective i)) := by
  obtain ⟨p₃,p₄,p₅,p₆,p₁₈,pg⟩ := prices_good i
  have h₆ := cw X hu 6 (by decide) (by decide)
  rw [delta, reference_moment] at h₆
  have h₆' : 0 ≤ zSum X (fun z => z^6-(refMean 6 : ℝ)) := by
    simpa only [zSum, pairSum, Finset.sum_sub_distrib, ← pairSum_constant (refMean 6 : ℝ)]
      using h₆
  exact mode_sum_of_residual hu hc hH i (row i) (fun _ => residual_pos i)
    (sum_priced _ h₆' (cheb1_nonneg hu) (cheb2_nonneg hu) (cheb3_nonneg hu)
      ⟨p₃,p₄,p₅,p₆⟩) p₁₈ pg

end Subharmonic.Ordinary
