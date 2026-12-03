import Subharmonic.Beta
import Subharmonic.Normalization

namespace Subharmonic

theorem delta_eq_beta_gap (X : Cloud) (f : ℝ → ℝ) :
    delta X f = Beta.gap f (edgeZ X) (edgeZ Q) := delta_edges X f

/-- Every resolvent comparison holds, with a strict gap at one interior
parameter. The continuous mixture then strictly separates the physical energies. -/
theorem strict_of_resolvents {s : ℝ} {X : Cloud} (hl : -2 < s) (hu : s < 2)
    (hx : Admissible s X) (h : Beta.StrictResolventGap (edgeZ X) (edgeZ Q)) :
    energy s Q < energy s X :=
  have hq (e : Edge) : edgeZ Q e < 1 := lt_of_le_of_lt (edgeZ_Q_le e) (by norm_num)
  by
    apply sub_pos.mp
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [energy_gap_neg_power hs hx.1, delta_eq_beta_gap]
      exact mul_pos (by positivity) (Beta.negative_power (p := -s/2) ⟨by linarith, by linarith⟩
        _ _ (fun e => (edgeZ_bounds hx.1 e).2) (fun e => (hq e).le) h)
    · rw [energy_gap_log hx, delta_eq_beta_gap]
      exact mul_pos (by norm_num) (Beta.logarithmic _ _
        (edgeZ_lt_one hx.1 (hx.2 le_rfl)) hq h)
    · rw [energy_gap_pos_power hs hx.1, delta_eq_beta_gap, neg_div]
      exact mul_pos (by positivity) (Beta.positive_power (p := s/2) ⟨by linarith, by linarith⟩
        _ _ (edgeZ_lt_one hx.1 (hx.2 hs.le)) hq h)

end Subharmonic
