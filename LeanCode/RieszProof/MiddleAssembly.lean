import RieszProof.MiddleTransfer
import RieszProof.Assembly

/-! The relabeling and interval split of the continuous middle proof in Blueprint A16. -/
noncomputable section
namespace Riesz10S3.Middle

/-- A13, applied to a labeled competitor in a noncore cell. -/
def LowerExclusion : Prop :=
  ∀ (y : ℝ), 0.005 ≤ y → y ≤ 0.18 → ∀ X : Cloud, Minimizes (2*(1+y)) X →
    ¬Congruent X P → InSlab X ∨ InOrdinaryCell X → False

/-- A14, with the strict nonslab support supplied by the geometric cover. -/
def UpperOrdinaryExclusion : Prop :=
  ∀ (y : ℝ), 0.18 ≤ y → y ≤ 1.70 → ∀ X : Cloud, Minimizes (2*(1+y)) X →
    ¬Congruent X P → InOrdinaryCell X →
    (∀ i j, i≠j → -43/50 < inner ℝ (X i) (X j)) → False

/-- A15, with the minimum pair in positions 0 and 1. -/
def UpperSlabExclusion : Prop :=
  ∀ (y : ℝ), 0.18 ≤ y → y ≤ 1.70 → ∀ X : Cloud, Minimizes (2*(1+y)) X →
    ¬Congruent X P → InSlab X → MarkedMinimum X → False

theorem minimizer_relabel {s : ℝ} (hs : s ≠ 0) {X : Cloud} (hm : Minimizes s X)
    (σ : Equiv.Perm (Fin 10)) : Minimizes s (X ∘ σ) :=
  ⟨config_relabel hm.1 σ, fun Z hZ =>
    (energy_eq_of_congruent s hs (congruent_relabel X σ)).trans_le (hm.2 Z hZ)⟩

theorem classify_from_cells
    (cores : ∀ y : ℝ, 0.005 ≤ y → y ≤ 1.7 → CorePrices y)
    (lower : LowerExclusion) (ordinary : UpperOrdinaryExclusion) (slab : UpperSlabExclusion)
    (p : ℝ) (hl : 201/200 ≤ p) (hu : p ≤ 27/10) : PetersenAt p := by
  intro X hm
  let y := p-1
  have lo : 0.005 ≤ y := by dsimp [y]; linarith
  have hi : y ≤ 1.7 := by dsimp [y]; linarith
  have hp : 1+y = p := by dsimp [y]; ring
  have hcfg := hm.1
  by_contra hs
  have hWeak := hm.2 P harmonic_endpoint.1
  have wb := weak_competitor_budget_of_le305 (by linarith : 1<p) (by linarith) hcfg hWeak hs
  have hm' : Minimizes (2*(1+y)) X := hp.symm ▸ hm
  have rel (σ : Equiv.Perm (Fin 10)) := minimizer_relabel (by linarith : 2*(1+y) ≠ 0) hm' σ
  have bad (σ : Equiv.Perm (Fin 10)) : ¬ Congruent (X ∘ σ) P := fun h => hs (congruent_unlabel h)
  apply hs
  apply middle_interval hcfg (sep_of_weak wb) lo (by linarith only [hi])
  · intro σ yl yu floor hcore
    have m := rel σ
    exact congruent_unlabel (core_exclusion yl hi (cores y yl hi) m.1
      (m.2 P harmonic_endpoint.1) floor hcore)
  · intro σ yl yu reg
    exact False.elim (lower y yl yu _ (rel σ) (bad σ) (reg.imp And.right id))
  · intro σ yl yu floor reg
    exact False.elim (ordinary y yl yu _ (rel σ) (bad σ) reg floor)
  · intro σ yl yu hmark reg
    exact False.elim (slab y yl yu _ (rel σ) (bad σ) reg hmark)

end Riesz10S3.Middle
