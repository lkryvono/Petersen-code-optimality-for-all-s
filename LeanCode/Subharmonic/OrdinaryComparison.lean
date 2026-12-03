import Subharmonic.Ordinary
import Subharmonic.OrdinaryWeighted
import Subharmonic.Control
import Subharmonic.Truncation

/-! The verified finite controls exclude capped ordinary cells for the
entire continuous exponent interval. -/
noncomputable section
namespace Subharmonic
open Finset

/-- Certified strict bound on the degree-47 polynomial for every parameter
in the closed Bernstein interval. -/
theorem ordinary_truncation_bound (cw : CohnWoo) {X : Cloud} (hx : UnitCloud X)
    (hc : Capped X) (hH : 9/20000 ≤ H X) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1) :
    45 * (3*(2/3)^48) < delta X (fun v => v + Series.partialSum b v) := by
  have hweighted := Ordinary.weighted_strict (fun i => Control.weight i b) (Series.coeff b)
    (fun i _ => Control.weight_nonneg i hb hu) (Control.weight_sum b)
    (fun n hn => Control.interpolate b (Series.coeff b) rfl (fun _ => rfl) n (by omega))
    (Ordinary.cloud_modes_pos cw hx hc hH)
  simpa only [Ordinary.tailAllowance, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_div,
    Series.partialSum] using hweighted

/-- Every capped ordinary-cell competitor above the harmonic threshold
has strictly larger signed energy than the two pentagons. -/
theorem ordinary_strict (cw : CohnWoo) {s : ℝ} {X : Cloud}
    (hs : -2 < s) (hs' : s < 2) (hx : Admissible s X) (hc : Capped X)
    (hH : 9/20000 < H X) : energy s Q < energy s X :=
  ordinary_strict_of_truncation hs hs' hx hc
    (ordinary_truncation_bound cw hx.1 hc hH.le ((1+s/2)/2) (by linarith) (by linarith))

/-- info: 'Subharmonic.ordinary_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Subharmonic.ordinary_strict

end Subharmonic
