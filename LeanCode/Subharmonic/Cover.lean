import Subharmonic.Basic
import RieszProof.MiddleCover
import RieszProof.Endpoint

/-! The geometric alternatives in Sections 4–7 of `pentagons.tex`. -/

noncomputable section
namespace Subharmonic

open Riesz10S3.Middle S3N10

/-- Three minimum-pair slabs and 77 other ordinary cells. -/
def OrdinaryCell (X : Cloud) : Prop := InSlab X ∨ InOrdinaryCell X

theorem capped_dot {X : Cloud} (h : Capped X) {i j : Fin 10} (hij : i ≠ j) :
    inner ℝ (X i) (X j) < 1/2 := by
  linarith only [show (1 + inner ℝ (X i) (X j)) / 2 < 3/4 from h i j hij]

theorem capped_relabel {X : Cloud} (h : Capped X) (σ : Equiv.Perm (Fin 10)) :
    Capped (X ∘ σ) := fun i j hij => h (σ i) (σ j) (σ.injective.ne hij)

/-- The fixed support cap suffices for the harmonic cover at every exponent. The
strict lower support in the pentagon branch is retained from the minimum-pair split. -/
theorem capped_cover {X : Cloud} (hx : UnitCloud X) (hcap : Capped X) :
    ∃ σ : Equiv.Perm (Fin 10),
      OrdinaryCell (X ∘ σ) ∨ InCell 100 ivP (X ∘ σ) ∨
        (InCell 100 ivQ (X ∘ σ) ∧ DeepIs codeC5C5 (X ∘ σ) ∧
          ∀ i j, i ≠ j → -43/50 < inner ℝ (X (σ i)) (X (σ j))) :=
  let ⟨σ, hc⟩ := middle_cover X hx
    (fun _ _ hij => (capped_dot hcap hij).trans (by norm_num))
  ⟨σ, hc.elim (fun hs => Or.inl (Or.inl hs.2)) (fun h => h.2.elim
    (fun ho => Or.inl (Or.inr ho)) (fun core => core.elim (fun hp => Or.inr (Or.inl hp))
      (fun hq => Or.inr (Or.inr ⟨hq.1, hq.2, h.1⟩))))⟩

theorem capped_config {X : Cloud} (hx : UnitCloud X) (hcap : Capped X) :
    Riesz10S3.IsConfiguration X :=
  ⟨hx, fun i j e => Classical.byContradiction (fun h =>
    have ht : inner ℝ (X i) (X i) < 1/2 := by simpa only [← e] using (capped_dot hcap (i := i) (j := j) h)
    have hself : inner ℝ (X i) (X i) = 1 := by simp [hx i]
    by linarith only [ht, hself])⟩

theorem capped_H_nonneg {X : Cloud} (hx : UnitCloud X) (hcap : Capped X) : 0 ≤ H X :=
  sub_nonneg.mpr ((Riesz10S3.harmonic_endpoint.2.2.2 X (capped_config hx hcap)).1.trans_eq
    (Riesz10S3.energy_two_eq_harmonic X))

theorem H_relabel (X : Cloud) (σ : Equiv.Perm (Fin 10)) : H (X ∘ σ) = H X :=
  congrArg (· - 45/2) (energyE_comp_perm X σ)

theorem zSum_relabel (X : Cloud) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin 10)) :
    zSum (X ∘ σ) f = zSum X f := by
  simpa only [zSum, z, Function.comp_apply, pairSum, CellP.pairSum, Finset.filter_lt_eq_Ioi] using
    CellP.pairSum_perm (fun i j => f (z X i j))
      (fun i j => congrArg f (congrArg (fun t : ℝ => (1+t)/2) (real_inner_comm _ _))) σ

theorem delta_relabel (X : Cloud) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin 10)) :
    delta (X ∘ σ) f = delta X f := congrArg (· - zSum Q f) (zSum_relabel X f σ)

theorem E4_relabel (X : Cloud) (σ : Equiv.Perm (Fin 10)) : E4 (X ∘ σ) = E4 X :=
  zSum_relabel X _ σ

private theorem unlabel_Q {X : Cloud} {σ : Equiv.Perm (Fin 10)}
    (h : Congruent (X ∘ σ) Q) : Congruent X Q :=
  let ⟨U, τ, hU⟩ := h
  ⟨U, σ.symm.trans τ, fun i => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using (hU (σ.symm i))⟩

/-- Section 7. A capped cloud off the pentagon orbit pays either the ordinary
harmonic margin or the strict fourth-energy gate. All three cell estimates may
be supplied at the labelling in which the harmonic cover locates the cloud. -/
theorem capped_dispatch {X : Cloud} (hx : UnitCloud X) (hc : Capped X) (hne : ¬Congruent X Q)
    (ordinary : ∀ Y, UnitCloud Y → Capped Y → OrdinaryCell Y → 9/20000 < H Y)
    (pCore : ∀ Y, UnitCloud Y → InCell 100 ivP Y → 0 < 55/8 * H Y - (E4 Y - 49/4))
    (qCore : ∀ Y, UnitCloud Y → InCell 100 ivQ Y → DeepIs codeC5C5 Y →
      (∀ i j, i ≠ j → -43/50 < inner ℝ (Y i) (Y j)) → Capped Y →
      Congruent Y Q ∨ 0 < 55/8 * H Y - (E4 Y - 49/4)) :
    9/20000 < H X ∨ 0 < 55/8 * H X - (E4 X - 49/4) :=
  let ⟨σ, branches⟩ := capped_cover hx hc
  have hy : UnitCloud (X ∘ σ) := fun i => hx (σ i)
  have hcy := capped_relabel hc σ
  have fromGate : 0 < 55/8 * H (X ∘ σ) - (E4 (X ∘ σ) - 49/4) →
      0 < 55/8 * H X - (E4 X - 49/4) := by simp only [H_relabel, E4_relabel, imp_self]
  branches.elim (fun ho => Or.inl <| (H_relabel X σ) ▸ ordinary _ hy hcy ho) (fun cores =>
    Or.inr <| fromGate <| cores.elim (pCore _ hy) (fun hq =>
      (qCore _ hy hq.1 hq.2.1 hq.2.2 hcy).resolve_left (fun h => hne (unlabel_Q h))))

end Subharmonic
