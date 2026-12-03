import S3N10.Cover
import RieszProof.Basic

/-! Minimum-pair information used when transferring the harmonic cover to Riesz energies. -/

namespace Riesz10S3.Middle

open S3N10 Finset

def MarkedMinimum (x : Fin 10 → E4) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (x 0) (x 1) ≤ inner ℝ (x i) (x j)

def InSlab (x : Fin 10 → E4) : Prop :=
  InCell 1000 (ivS (-1000, -950) (-799, 570) (-1000, 570)) x ∨
  InCell 500 (ivS (-475, -450) (-436, 285) (-475, 285)) x ∨
  InCell 100 (ivS (-90, -86) (-90, 57) (-90, 57)) x

def InOrdinaryCell (x : Fin 10 → E4) : Prop :=
  InCell 100 ivK x ∨
  (∃ c, c < 77 ∧ deepCode c ≠ 0 ∧ deepCode c ≠ codeC5C5 ∧ InCell 100 (ivE (deepCode c)) x) ∨
  InCell 100 ivX x

def InCore (x : Fin 10 → E4) : Prop :=
  InCell 100 ivP x ∨ (InCell 100 ivQ x ∧ DeepIs codeC5C5 x)

/-- Retain the minimum pair after relabeling and the strict lower support in the other cells. -/
theorem middle_cover (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) (hs : Separated x) :
    ∃ σ : Equiv.Perm (Fin 10),
      (MarkedMinimum (x ∘ σ) ∧ InSlab (x ∘ σ)) ∨
      ((∀ i j, i ≠ j → -43 / 50 < inner ℝ ((x ∘ σ) i) ((x ∘ σ) j)) ∧
        (InOrdinaryCell (x ∘ σ) ∨ InCore (x ∘ σ))) := by
  obtain ⟨i, _, j, _, hij, hmin⟩ := exists_min_pair x univ (by simp)
  have hminimum (σ : Equiv.Perm (Fin 10)) (a b : Fin 10) (hab : a ≠ b) :
      inner ℝ (x i) (x j) ≤ inner ℝ ((x ∘ σ) a) ((x ∘ σ) b) :=
    hmin _ (mem_univ _) _ (mem_univ _) (fun h => hab (σ.injective h))
  by_cases hcut : inner ℝ (x i) (x j) ≤ -43 / 50
  · obtain ⟨σ, h0, h1⟩ := Cover.relabel_two hij
    have h01 : inner ℝ ((x ∘ σ) 0) ((x ∘ σ) 1) = inner ℝ (x i) (x j) := by
      simp only [Function.comp_apply, h0, h1]
    have hσ : Separated (x ∘ σ) := fun a b hab => hs _ _ (fun h => hab (σ.injective h))
    refine ⟨σ, Or.inl ⟨fun a b hab => h01.trans_le (hminimum σ a b hab), ?_⟩⟩
    rcases le_or_gt (inner ℝ (x i) (x j)) (-19 / 20) with h | h
    · exact Or.inl (Cover.inCell_slab0 (fun a => hx (σ a)) hσ (h01.trans_le h))
    rcases le_or_gt (inner ℝ (x i) (x j)) (-9 / 10) with h' | h'
    · exact Or.inr (Or.inl (Cover.inCell_slab1 (fun a => hx (σ a)) hσ
        (h01.trans_le h') (fun a b hab => h.trans_le (hminimum σ a b hab))))
    exact Or.inr (Or.inr (Cover.inCell_slab2 hσ (h01.trans_le hcut)
      (fun a b hab => h'.trans_le (hminimum σ a b hab))))
  · obtain ⟨σ, hcell⟩ := cover x hx hs
    have hfloor (a b : Fin 10) (hab : a ≠ b) :
        -43 / 50 < inner ℝ ((x ∘ σ) a) ((x ∘ σ) b) :=
      (lt_of_not_ge hcut).trans_le (hminimum σ a b hab)
    refine ⟨σ, Or.inr ⟨hfloor, ?_⟩⟩
    have min01 := hfloor 0 1 (by decide)
    norm_num at min01
    rcases hcell with h | h | h | hk | he | hx' | hp | hq
    · have hh := (h 0 1 (by decide)).2
      change 1000 * inner ℝ ((x ∘ σ) 0) ((x ∘ σ) 1) ≤ (-950 : ℤ) at hh
      norm_num at hh
      linarith only [hh, min01]
    · have hh := (h 0 1 (by decide)).2
      change 500 * inner ℝ ((x ∘ σ) 0) ((x ∘ σ) 1) ≤ (-450 : ℤ) at hh
      norm_num at hh
      linarith only [hh, min01]
    · have hh := (h 0 1 (by decide)).2
      change 100 * inner ℝ ((x ∘ σ) 0) ((x ∘ σ) 1) ≤ (-86 : ℤ) at hh
      norm_num at hh
      linarith only [hh, min01]
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr (Or.inl he))
    · exact Or.inl (Or.inr (Or.inr hx'))
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hq)

/-- Assemble the two closed middle exponent bands from A10, A13, A14, A15 and the
strengthened harmonic cover. The branch estimates are for the fixed competing cloud. -/
theorem middle_interval {y : ℝ} {X : Cloud} (hX : IsConfiguration X) (hs : Separated X)
    (hy : 0.005 ≤ y) (hy' : y ≤ 1.70)
    (cores : ∀ σ : Equiv.Perm (Fin 10), 0.005 ≤ y → y ≤ 1.70 →
      (∀ i j, i ≠ j → -43 / 50 < inner ℝ ((X ∘ σ) i) ((X ∘ σ) j)) →
      InCore (X ∘ σ) → Congruent X P)
    (lower : ∀ σ : Equiv.Perm (Fin 10), 0.005 ≤ y → y ≤ 0.18 →
      ((MarkedMinimum (X ∘ σ) ∧ InSlab (X ∘ σ)) ∨ InOrdinaryCell (X ∘ σ)) → Congruent X P)
    (ordinary : ∀ σ : Equiv.Perm (Fin 10), 0.18 ≤ y → y ≤ 1.70 →
      (∀ i j, i ≠ j → -43 / 50 < inner ℝ ((X ∘ σ) i) ((X ∘ σ) j)) →
      InOrdinaryCell (X ∘ σ) → Congruent X P)
    (slabs : ∀ σ : Equiv.Perm (Fin 10), 0.18 ≤ y → y ≤ 1.70 →
      MarkedMinimum (X ∘ σ) → InSlab (X ∘ σ) → Congruent X P) : Congruent X P := by
  obtain ⟨σ, hslab | ⟨hfloor, hcell | hcore⟩⟩ := middle_cover X hX.1 hs
  · exact (le_total y 0.18).elim (fun h => lower σ hy h (Or.inl hslab))
      (fun h => slabs σ h hy' hslab.1 hslab.2)
  · exact (le_total y 0.18).elim (fun h => lower σ hy h (Or.inr hcell))
      (fun h => ordinary σ h hy' hfloor hcell)
  · exact cores σ hy hy' hfloor hcore

end Riesz10S3.Middle
