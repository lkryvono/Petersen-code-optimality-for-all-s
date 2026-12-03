import Subharmonic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Subharmonic
noncomputable section

def edgeSet : Finset ((_ : Fin 10) × Fin 10) := Finset.univ.sigma Finset.Ioi
abbrev Edge := ↥edgeSet
def edgeZ (X : Cloud) (e : Edge) : ℝ := z X e.val.1 e.val.2
theorem edge_lt (e : Edge) : e.val.1 < e.val.2 :=
  Finset.mem_Ioi.mp (Finset.mem_sigma.mp e.property).2

theorem pairSum_edges (f : Fin 10 → Fin 10 → ℝ) :
    pairSum f = ∑ e : Edge, f e.val.1 e.val.2 := by
  exact (Finset.sum_sigma _ _ _).symm.trans
    (Finset.sum_attach edgeSet (fun e => f e.1 e.2)).symm

theorem delta_edges (X : Cloud) (f : ℝ → ℝ) :
    delta X f = ∑ e : Edge, (f (edgeZ X e) - f (edgeZ Q e)) := by
  simp only [delta, zSum, pairSum_edges, edgeZ, Finset.sum_sub_distrib]

theorem edgeZ_bounds {X : Cloud} (hu : UnitCloud X) (e : Edge) :
    0 ≤ edgeZ X e ∧ edgeZ X e ≤ 1 := by
  have h := abs_real_inner_le_norm (X e.val.1) (X e.val.2)
  simp only [hu _, mul_one, abs_le] at h
  constructor <;> unfold edgeZ z <;> linarith

theorem dist_sq_eq_four {X : Cloud} (hu : UnitCloud X) (e : Edge) :
    dist (X e.val.1) (X e.val.2) ^ 2 = 4 * (1 - edgeZ X e) := by
  rw [dist_eq_norm, norm_sub_sq_real, hu _, hu _]
  unfold edgeZ z
  ring

theorem edgeZ_lt_one {X : Cloud} (hu : UnitCloud X) (hinj : Function.Injective X) (e : Edge) :
    edgeZ X e < 1 := by
  nlinarith only [dist_sq_eq_four hu e, sq_pos_of_pos (dist_pos.mpr (hinj.ne (edge_lt e).ne))]

end
end Subharmonic
