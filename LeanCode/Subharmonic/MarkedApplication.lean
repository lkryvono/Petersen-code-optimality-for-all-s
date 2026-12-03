import Subharmonic.Marked
import Subharmonic.BetaCloud
import Subharmonic.TransferContact

/-! The small-parameter Hermite comparison and the seven marked-edge
certificates cover the full support of the positive mixture. -/
namespace Subharmonic

theorem uncapped_resolvent_gap (cw : CohnWoo) {X : Cloud}
    (hx : UnitCloud X) (h : ¬ Capped X) :
    Beta.StrictResolventGap (edgeZ X) (edgeZ Q) := by
  have hm : Resolvent.Moments (edgeZ X) (edgeZ Q) := fun k h₁ h₂ => by
    simpa only [delta_edges, Resolvent.gap] using moments_one_to_six cw hx k h₁ h₂
  have large {a : ℝ} (ha : 13/20 ≤ a) (ha' : a < 1) :
      0 < Beta.gap (Beta.psi a) (edgeZ X) (edgeZ Q) := by
    simpa only [delta_edges, Beta.gap, Beta.psi, psi] using
      Marked.uncapped_resolvent_strict cw hx h ha ha'
  refine ⟨fun a ha => ?_, 3/4, ⟨by norm_num, by norm_num⟩, large (by norm_num) (by norm_num)⟩
  by_cases hb : 13/20 ≤ a
  · exact (large hb ha.2).le
  · exact Resolvent.small_gap hm (edgeZ_bounds hx) (edgeZ_bounds (admissible_Q 0).1)
      edgeZ_Q_D ha.1 (by linarith)

theorem uncapped_energy_strict (cw : CohnWoo) {s : ℝ} {X : Cloud}
    (hl : -2 < s) (hr : s < 2) (hx : Admissible s X) (h : ¬ Capped X) :
    energy s Q < energy s X :=
  strict_of_resolvents hl hr hx (uncapped_resolvent_gap cw hx.1 h)

#print axioms uncapped_energy_strict

end Subharmonic
