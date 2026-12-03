import RieszProof.MiddleFixedTotals
import RieszProof.VerifiedPowers

/-! Lower-band harmonic cell dispatch and the fixed certificate prices on the
original labeled configurations. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments

def FixedPayment (c : Cell) (X : Cloud) : Prop :=
  let r := (fixedData c).1
  (r.a:ℝ)*(margin c:ℝ) + pairSum (fixedColumnsValue c r X) - (fixedCharge c r:ℝ) ≤
    (r.a:ℝ)*harmonicGap X

/-- A weak minimizer in one of the eighty noncore cells is registered with its actual
cell inequalities. Only the EP5P2 window above y=.10 can survive the fifteen fixed-row tests. -/
theorem lower_only_window {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18)
    {X : Cloud} (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    (hcell : InSlab X ∨ InOrdinaryCell X)
    (hbudget : harmonicGap X ≤ 639/377090 ∧ centroidSq X ≤ 0.65*harmonicJ X ∧
      Moments.bandTarget 0.216 X ≤ 0 ∧ (y ≤ 0.10 → Moments.bandTarget 0.14 X ≤ 0))
    (hpay : ∀ c ∈ lowerFixed ++ [.EP5P2], InCell (denominatorFor c) (intervalsFor c) X → FixedPayment c X) :
    0.10 < y ∧ InCell (denominatorFor .EP5P2) (intervalsFor .EP5P2) X := by
  have hb := weak_competitor_budget_of_le305 (p := 1+y) (by linarith only [lo])
    (by linarith only [hi]) hX (hmin _ harmonic_endpoint.1) hn
  have hs := sep_of_weak hb
  have hcf := centroid_budget_of_weak_bounds hX (fun i j hij => (hb.cap i j hij).le)
    hb.harmonic.le hb.centroid.le hb.slack.le (fun e he => (hb.variance e he).2.le)
  obtain ⟨c,hc,hin⟩ : ∃ c ∈ noncore, InCell (denominatorFor c) (intervalsFor c) X := by
    rcases hcell with h | h
    · exact slab_registered h
    · obtain ⟨c,hc,hin⟩ := ordinary_registered h
      exact ⟨c,nonslab_subset_noncore hc,hin⟩
  have hm := margin_of_inCell c hc X hX.1 hin
  rw [energyE_gap] at hm
  have hsmall : CellCert.margin c ≤ 639 / 377090 :=
    Rat.cast_le.mp ((hm.trans hbudget.1).trans (by norm_num : (639 / 377090 : ℝ) ≤ ((639 / 377090 : ℚ) : ℝ)))
  have inv := List.all_eq_true.mp lower_band_inventory.2.2.2 c hc
  have hc' : c ∈ lowerFixed ++ [.EP5P2] := by simpa [hsmall] using inv
  have hp := fixed_target_pos c hc' hX hs hin hcf hbudget.2.1 hbudget.1
    (powerGap_nonneg hX.1 7 (by decide)) (hpay c hc' hin)
  by_cases eq : c = .EP5P2
  · subst c
    simp only [if_true] at hp
    exact ⟨lt_of_not_ge (fun h => hp.not_ge (hbudget.2.2.2 h)),hin⟩
  · rw [if_neg eq] at hp
    exact (hp.not_ge hbudget.2.2.1).elim

/-- If .005 ≤ y ≤ .10, all noncore cells are eliminated by the fixed rows alone. -/
theorem lower_fixed_first_tenth {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.10)
    {X : Cloud} (hX : IsConfiguration X) (hmin : ∀ Y, IsConfiguration Y →
      energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) (hcell : InSlab X ∨ InOrdinaryCell X)
    (hbudget : harmonicGap X ≤ 639/377090 ∧ centroidSq X ≤ 0.65*harmonicJ X ∧
      Moments.bandTarget 0.216 X ≤ 0 ∧ (y ≤ 0.10 → Moments.bandTarget 0.14 X ≤ 0))
    (hpay : ∀ c ∈ lowerFixed ++ [.EP5P2], InCell (denominatorFor c) (intervalsFor c) X → FixedPayment c X) :
    Congruent X P := by
  by_contra hn
  exact hi.not_gt (lower_only_window lo (hi.trans (by norm_num)) hX hn hmin hcell hbudget hpay).1

end Riesz10S3.Middle