import Subharmonic.CohnWoo
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-! Extension of the three distinct-code comparisons to configurations with
coincident sites by continuity of the polynomial energy. -/
namespace Subharmonic
open Set Metric

def CohnWooDistinct : Prop :=
  ∀ X : Cloud, UnitCloud X → Function.Injective X → ∀ k : ℕ, 4 ≤ k → k ≤ 6 →
    0 ≤ delta X (fun v => v^k)

abbrev Sphere := Metric.sphere (0 : Riesz10S3.Point) 1

private theorem sphere_ball_infinite (u : Sphere) {r : ℝ} (hr : 0 < r) :
    (ball u r).Infinite := by
  have : ConnectedSpace Sphere := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      0 (by norm_num : (0 : ℝ) ≤ 1))
  let q (i : Fin 10) : Sphere := ⟨Q i, by simpa using (admissible_Q 0).1 i⟩
  have : Nontrivial Sphere := ⟨q 0, q 1, fun e => (by decide : (0:Fin 10) ≠ 1)
    ((admissible_Q 0).2 le_rfl (congrArg Subtype.val e))⟩
  exact infinite_of_mem_nhds u (ball_mem_nhds u hr)

private theorem perturb {r : ℝ} (hr : 0 < r) (n : ℕ) (F : Fin n → Sphere) :
    ∃ G : Fin n → Sphere, Function.Injective G ∧ ∀ i, dist (G i) (F i) < r := by
  induction n with
  | zero => exact ⟨F, Function.injective_of_subsingleton _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨G, hi, hG⟩ := ih (fun i => F i.succ)
    obtain ⟨p, hp, hp'⟩ := (sphere_ball_infinite (F 0) hr).exists_notMem_finite (Set.finite_range G)
    exact ⟨Fin.cons p G, Fin.cons_injective_of_injective hp' hi, Fin.cases hp hG⟩

theorem dense_injective : Dense {Y : Fin 10 → Sphere | Function.Injective Y} := by
  refine Metric.dense_iff.mpr fun F r hr => ?_
  obtain ⟨G, hi, hg⟩ := perturb hr 10 F
  exact ⟨G, (dist_pi_lt_iff hr).mpr hg, hi⟩

theorem cohnWoo456_of_distinct (h : CohnWooDistinct) : CohnWoo456 := by
  intro X hu k hk hk'
  let F (Y : Fin 10 → Sphere) := delta (fun i => (Y i).1) fun v => v^k
  have hc : Continuous F := by
    unfold F delta zSum pairSum z
    fun_prop
  have hsub : {Y : Fin 10 → Sphere | Function.Injective Y} ⊆ {Y | 0 ≤ F Y} :=
    fun Y hy => h (fun i => (Y i).1) (fun i => by simpa using (Y i).2)
      (Subtype.val_injective.comp hy) k hk hk'
  let Y (i : Fin 10) : Sphere := ⟨X i, by simpa using hu i⟩
  exact (closure_minimal hsub (isClosed_le continuous_const hc) (dense_injective Y) :
    Y ∈ {Z | 0 ≤ F Z})

end Subharmonic
