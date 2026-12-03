import RieszProof.MiddleWindowApplication
import RieszProof.MiddleLowerDispatch
import RieszProof.VerifiedLowerBand

/-! Dispatch the original C8 and C9 rows against their actual exponent ranges.
The all-window price proposition has exactly the type exported by the C9 kernel checker. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments CellCert.WindowPoly

def CertifiedWindowPrices : Prop :=
  ∀ (c : Cell) (w : Window), w ∈ windows c → ∀ (t : Fin c.cert.nt) (u : Bool), Price c w t u

/-- Close a whole window family from exact interval adjacency and its retained harmonic payments. -/
theorem registered_window_exclusion (C9 : CertifiedWindowPrices) {c : Cell} (hc : c ∈ windowCells)
    {X : Cloud} (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.485)
    {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) (startle : (start c:ℝ) ≤ y)
    (hweak : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hpay : ∀ w ∈ windows c, WindowPayment c w X) : False := by
  obtain ⟨w,hw,wl,wr⟩ := exists_window c hc startle (by norm_num; linarith only [hi])
  exact window_exclusion hc hw (C9 c w hw) hX hn hin hcap lo hi wl wr hweak (hpay w hw)

def ep5First : Window := (windows .EP5P2)[0]'(by decide +kernel)

theorem ep5First_registered : ep5First ∈ windows .EP5P2 ∧ ep5First.lo = 1/10 ∧ ep5First.hi = 1/5 := by
  decide +kernel

/-- Physical support and margin of the last possible lower cell, including endpoints. -/
theorem ep5_lower_geometry {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell (denominatorFor .EP5P2) (intervalsFor .EP5P2) X) :
    0.00045 < energyE X - 45/2 ∧ ∀ i j, i ≠ j → -43/50 ≤ inner ℝ (X i) (X j) := by
  have hmem : Cell.EP5P2 ∈ nonslab := by decide +kernel
  have hm := of_decide_eq_true (List.all_eq_true.mp margin_minima.2.1 _ hmem)
  have hm' : ((62214615/137438953472:Rat):ℝ) ≤ (margin .EP5P2:ℝ) := Rat.cast_le.mpr hm
  have hx := margin_of_inCell .EP5P2 (nonslab_subset_noncore hmem) X hX.1 hin
  norm_num at hm'
  refine ⟨by linarith only [hm',hx], ?_⟩
  intro i j hne
  have hl : ∀ a b : Fin 10, (-86:ℤ) ≤ (intervalsFor .EP5P2 a b).1 := by decide +kernel
  have hnum : (-86:ℝ) ≤ ((intervalsFor .EP5P2 i j).1:ℝ) := by exact_mod_cast hl i j
  have h := (hin i j hne).1
  change ((intervalsFor .EP5P2 i j).1:ℝ) ≤ (100:ℝ)*_ at h
  linarith only [h,hnum]

/-- The C7 bounds and actual registered harmonic margins eliminate 65 cells before
any selected-column or window estimate is used. -/
theorem lower_registered_survivors {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18)
    {X : Cloud} (hX : IsConfiguration X) (hn : ¬Congruent X P) (hmin : ∀ Y, IsConfiguration Y →
      energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) (hcell : InSlab X ∨ InOrdinaryCell X) :
    ∃ c ∈ lowerFixed ++ [.EP5P2], InCell (denominatorFor c) (intervalsFor c) X := by
  obtain ⟨c,hc,hin⟩ : ∃ c ∈ noncore, InCell (denominatorFor c) (intervalsFor c) X := by
    rcases hcell with h | h
    · exact slab_registered h
    · obtain ⟨c,hc,hin⟩ := ordinary_registered h
      exact ⟨c,nonslab_subset_noncore hc,hin⟩
  have hH := (certified_lower_bounds lo hi hX hn hmin).1
  have hm := margin_of_inCell c hc X hX.1 hin
  rw [energyE_gap] at hm
  have hs : margin c ≤ 639/377090 := Rat.cast_le.mp ((hm.trans hH).trans
    (by norm_num : (639/377090:ℝ) ≤ ((639/377090:Rat):ℝ)))
  have inv := List.all_eq_true.mp lower_band_inventory.2.2.2 c hc
  exact ⟨c,by simpa [hs] using inv,hin⟩

end Riesz10S3.Middle