import Subharmonic.TransferContact
import Subharmonic.BetaCloud
import Subharmonic.Moments
import Subharmonic.Cover
import Subharmonic.QCoreReference

namespace Subharmonic
noncomputable section

/-- Section 2 applied to a capped configuration with positive fixed-gate
surplus. The parameter 7/8 gives the strict gap used in the beta integral. -/
theorem core_resolvent_gap (cw : CohnWoo) {X : Cloud}
    (hx : UnitCloud X) (hcap : Capped X) (hgate : 0 < 55/8 * H X - (E4 X - 49/4)) :
    Beta.StrictResolventGap (edgeZ X) (edgeZ Q) := by
  have hm : Resolvent.Moments (edgeZ X) (edgeZ Q) := fun j hj hk =>
    (moments_one_to_six cw hx j hj hk).trans_eq (delta_edges X (fun v => v^j))
  have hxb (e : Edge) : 0 ≤ edgeZ X e ∧ edgeZ X e ≤ 3/4 :=
    ⟨(edgeZ_bounds hx e).1,(hcap _ _ (edge_lt e).ne).le⟩
  have hqb (e : Edge) : 0 ≤ edgeZ Q e ∧ edgeZ Q e ≤ 3/4 :=
    ⟨(edgeZ_bounds (admissible_Q 0).1 e).1,(edgeZ_Q_le e).trans (by norm_num)⟩
  have h₂ : Resolvent.gap Resolvent.w (edgeZ X) (edgeZ Q) = H X := by
    rw [← show delta X w = Resolvent.gap Resolvent.w (edgeZ X) (edgeZ Q) from delta_edges X w]
    change zSum X QCore.w - zSum Q QCore.w = S3N10.energyE X - 45/2
    rw [QCore.zSum_w hx,QCore.reference_w.1]
  have h₄ : Resolvent.gap (fun t => Resolvent.w t ^ 2) (edgeZ X) (edgeZ Q) = E4 X - 49/4 := by
    rw [← show delta X (fun t => w t^2) = Resolvent.gap (fun t => Resolvent.w t^2)
      (edgeZ X) (edgeZ Q) from delta_edges X _,delta,E4]
    change zSum X (fun t => QCore.w t^2) - zSum Q (fun t => QCore.w t^2) =
      zSum X (fun t => QCore.w t^2) - 49/4
    rw [QCore.reference_w.2]
  have hH : 0 ≤ Resolvent.gap Resolvent.w (edgeZ X) (edgeZ Q) := h₂.symm ▸ capped_H_nonneg hx hcap
  have hG := sub_pos.mp hgate
  rw [← h₄,← h₂] at hG
  exact ⟨fun a ha => Resolvent.capped_gap hm hxb hqb edgeZ_Q_D hH hG.le ha.1 ha.2,
    7/8, by norm_num [Set.mem_Ioo],
    Resolvent.capped_gap_strict hm hxb hqb edgeZ_Q_D hH hG (by norm_num) (by norm_num)⟩

theorem strict_of_core_gate (cw : CohnWoo) {s : ℝ} {X : Cloud}
    (hx : Admissible s X) (hl : -2 < s) (hu : s < 2) (hcap : Capped X)
    (hgate : 0 < 55/8 * H X - (E4 X - 49/4)) : energy s Q < energy s X :=
  strict_of_resolvents hl hu hx (core_resolvent_gap cw hx.1 hcap hgate)

#print axioms core_resolvent_gap
#print axioms strict_of_core_gate

end
end Subharmonic
