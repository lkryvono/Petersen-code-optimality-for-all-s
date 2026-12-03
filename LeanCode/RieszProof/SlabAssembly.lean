import RieszProof.SlabSupport
import RieszProof.SlabOrderedPayment
import RieszProof.SlabWindowPayment
import RieszProof.CellCertS1Cloud
import RieszProof.MiddleWindowApplication

noncomputable section
namespace Riesz10S3.Slabs
open Finset Moments CellCert ScalarBivar CellCert.WindowPoly

/-- The assembly consumes only the four C10 cap tests, the S1 price, and the S2 window
price and row-completion theorems. All are stated on the original labelled cloud. -/
theorem slab_middle_from_prices {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hX : IsConfiguration X) (hweak : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hNP : ¬ Congruent X P) (reg : Middle.InSlab X) (hrect : CapRectangles y)
    (s1 : ∀ x : ℝ, 0.15 ≤ x → x ≤ 4.71 → 0 < normalized y x + S1.q y x)
    (prices : ∀ w ∈ windows .S2, ∀ (tau : Fin Cell.S2.cert.nt) (u : Bool), Price .S2 w tau u)
    (payment : ∀ w ∈ windows .S2,
      6*(0.00094:ℝ) ≤ CAP.Wsos.dsum3 (HarmonicRetained.triangleSlack N10Cert.S2.cert N10Cert.S2.lab X) →
      Middle.WindowPayment .S2 w X) : False := by
  have hy : 0.005 ≤ y := by linarith
  have h7 := powerGap_nonneg hX.1 7 (by decide)
  rcases reg with h | h | h
  · exact s0_excluded hy hi hX hweak hNP h7 h hrect.debit
  · exact s1_excluded_of_scalar hX h hy hi h7 s1 (mixed_weak_drop_seventh hy hi hX hweak hNP h7)
  · have wb := weak_competitor_budget_of_le305 (p:=1+y) (by linarith) (by linarith) hX hweak hNP
    have hcap := s2_support (by linarith : 0.14 ≤ y) hi hX hweak hNP h7 h hrect
    have bound := s2_ordered_slack hX h (fun i j hij => (hcap i j hij).le) wb.frame
    have hm : Cell.S2 ∈ windowCells := by decide +kernel
    obtain ⟨w,hw,wl,wr⟩ := exists_window .S2 hm (y:=y) (by norm_num [start]; linarith)
      (by norm_num; linarith)
    exact Middle.window_exclusion hm hw (prices w hw) hX hNP h
      (fun i j hij => (hcap i j hij).le) hy hi wl wr hweak (payment w hw bound)

/-- Analytic slab exclusion specialized to the verified S2 row payments.
The remaining inputs are exactly the normalized scalar and rectangular tests in C9/C10. -/
theorem slab_middle_from_certificates {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hX : IsConfiguration X) (hweak : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hNP : ¬ Congruent X P) (reg : Middle.InSlab X) (hrect : CapRectangles y)
    (s1 : ∀ x : ℝ, 0.15 ≤ x → x ≤ 4.71 → 0 < normalized y x + S1.q y x)
    (prices : ∀ w ∈ windows .S2, ∀ (tau : Fin Cell.S2.cert.nt) (u : Bool), Price .S2 w tau u) :
    False := slab_middle_from_prices lo hi hX hweak hNP reg hrect s1 prices
      (fun w hw hslack => s2_window_payment hX w hw hslack)

end Riesz10S3.Slabs

