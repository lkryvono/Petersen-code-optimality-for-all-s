import RieszProof.MiddleWindowDispatch
import RieszProof.OrdinaryBand

/-! Final lower noncore classification. The upper part of the EP5P2 exception
uses precisely its first registered C9 window, and nothing from the other 141 windows. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments WindowPoly

/-- The initial lower interval needs no C9 window prices. -/
theorem lower_first_tenth_of_payments {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.10)
    {X : Cloud} (hX : IsConfiguration X) (hmin : ∀ Y, IsConfiguration Y →
      energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) (hcell : InSlab X ∨ InOrdinaryCell X)
    (hpay : ∀ c ∈ lowerFixed ++ [.EP5P2], InCell (denominatorFor c) (intervalsFor c) X → FixedPayment c X) :
    Congruent X P := by
  by_contra hn
  have hbud := certified_lower_bounds lo (hi.trans (by norm_num)) hX hn hmin
  exact hn (lower_fixed_first_tenth lo hi hX hmin hcell hbud hpay)

/-- Blueprint A13 after the retained harmonic row payments. The C9 hypothesis
concerns the two endpoint polynomials on the EP5P2 first window only. -/
theorem lower_family_of_payments {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18)
    {X : Cloud} (hX : IsConfiguration X) (hmin : ∀ Y, IsConfiguration Y →
      energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) (hcell : InSlab X ∨ InOrdinaryCell X)
    (hfixed : ∀ c ∈ lowerFixed ++ [.EP5P2], InCell (denominatorFor c) (intervalsFor c) X → FixedPayment c X)
    (hprices : ∀ (t : Fin Cell.EP5P2.cert.nt) (u : Bool), Price .EP5P2 ep5First t u)
    (hwin : InCell (denominatorFor .EP5P2) (intervalsFor .EP5P2) X → WindowPayment .EP5P2 ep5First X) :
    Congruent X P := by
  by_contra hn
  have hweak := hmin P harmonic_endpoint.1
  have hbud := certified_lower_bounds lo hi hX hn hmin
  obtain ⟨late,hin⟩ := lower_only_window lo hi hX hn hmin hcell hbud hfixed
  obtain ⟨hmargin,hfloor⟩ := ep5_lower_geometry hX hin
  have hi' := hi.trans (by norm_num : (0.18 : ℝ) ≤ 1.7)
  have dotcap := ordinary_dot_cap_of_margin lo hi' hX hn hweak hmargin hfloor
  obtain ⟨hreg,hlow,hupp⟩ := ep5First_registered
  have wl : (ep5First.lo : ℝ) ≤ y := by rw [hlow]; norm_num; linarith only [late]
  have wr : y ≤ (ep5First.hi : ℝ) := by rw [hupp]; norm_num; linarith only [hi]
  exact window_exclusion (c := .EP5P2) (by decide +kernel) hreg hprices hX hn hin
    (fun i j hij => (dotcap i j hij.ne).le) lo hi' wl wr hweak (hwin hin)

end Riesz10S3.Middle