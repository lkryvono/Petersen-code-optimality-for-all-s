import Subharmonic.Analytic
import Subharmonic.CohnWooDistinct
import Subharmonic.MarkedApplication
import Subharmonic.CoreTransfer
import Subharmonic.OrdinaryComparison
import Subharmonic.PCore
import Subharmonic.QCore
import Subharmonic.Registry
import Subharmonic.CWGlobal6

/-! Theorem 1 of `pentagons.tex`. The harmonic estimates and the three
sharp polynomial moment comparisons are supplied by checked certificates. -/
namespace Subharmonic
noncomputable section

private theorem p_gate (cw : CohnWoo) (X : Cloud) (hu : UnitCloud X)
    (hi : S3N10.InCell 100 S3N10.ivP X) : 0 < 55/8 * H X - (E4 X - 49/4) :=
  (by norm_num : (0:ℝ) < 45/2500).trans (PCore.certified_gate cw hu hi)

/-- Assemble the local estimates from the three polynomial comparisons. -/
theorem local_estimates_of_moments (hCW : CohnWoo456) : LocalEstimates :=
  let cw := cohnWoo_of_456 hCW
  { marked := fun _ => uncapped_resolvent_gap cw
    core := fun _ => core_resolvent_gap cw
    ordinaryPolynomial := fun _ => ordinary_truncation_bound cw
    ordinaryFloor := fun _ => ordinaryMargin
    pCore := p_gate cw
    qCore := fun _ hy hi hd hf hc => QCore.gate hy hi hd hf hc (moments_one_to_six cw hy) }

/-- All six inputs of the analytic theorem, with their witnesses supplied. -/
theorem verified_local_estimates : LocalEstimates :=
  local_estimates_of_moments (cohnWoo456_of_distinct certified_cohnWoo)

/-- The complete pentagon orbit and its sharp value throughout the open interval. -/
theorem pentagons_theorem : PentagonMinimum :=
  pentagons_of_local_estimates verified_local_estimates

/-- Pointwise spelling of the main result, including attainment. -/
theorem pentagons_minimize (s : ℝ) (hs₁ : -2 < s) (hs₂ : s < 2)
    (X : Cloud) (hX : Admissible s X) :
    Admissible s Q ∧ energy s Q = minimumValue s ∧
    minimumValue s ≤ energy s X ∧ (energy s X = minimumValue s ↔ Congruent X Q) :=
  ⟨(pentagons_theorem.1 s).1, (pentagons_theorem.1 s).2,
    pentagons_theorem.2 s hs₁ hs₂ X hX⟩

end
end Subharmonic
