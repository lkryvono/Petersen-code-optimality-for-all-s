import RieszProof.MiddleUpperWindows
import RieszProof.OrdinaryPaymentBridge
import RieszProof.ExceptionalTriangle

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments WindowPoly HarmonicRetained

def CertifiedPhysicalWindows : Prop :=
  ∀ (c : Cell), c ∈ windowCells → ∀ w ∈ windows c, Ordinary.PhysicalRowOK c (columnRow w)

/-- Spend the actual harmonic triangle surplus for every nonslab window cell. -/
theorem nonslab_ordered_slack {c : Cell} (hc : c ∈ nonslab) {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (cap : ∀ i j : Fin 10, i ≠ j → inner ℝ (X i) (X j) ≤ 0.485) :
    6*(reserve c:ℝ) ≤ CAP.Wsos.dsum3 (triangleSlack c.cert c.lab X) := by
  by_cases h : c = .EP3P2P2
  · subst c
    have hiv := inIv_of_inCell _ _ _ _ (interval_fits .EP3P2P2) X hin
    have hreserve := Exceptional.triangle_reserve hX hiv cap
    rw [sum_triangleSlack _ _ (labels_valid _) X]
    change 6*((15/10000:ℚ):ℝ) ≤ 6 * ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, triangleSlack N10Cert.EP3P2P2.cert N10Cert.EP3P2P2.lab X i j k
    norm_num
    linarith only [hreserve]
  · have hn : c ≠ .S2 := by
      intro e; subst c; exact (by decide +kernel : Cell.S2 ∉ nonslab) hc
    have hz : reserve c = 0 := by cases c <;> simp_all [reserve]
    rw [hz,Rat.cast_zero,mul_zero]
    exact Ordinary.zero_slack c X hX hin

/-- Nonslab window subcase of A14 with only its named numerical C9 price
and column correspondence inputs. The EP3P2P2 reserve is supplied here. -/
theorem upper_window_of_checks (C9 : CertifiedWindowPrices) {c : Cell} (hc : c ∈ windowCells)
    (hns : c ∈ nonslab) (check : ∀ w ∈ windows c, Ordinary.PhysicalRowOK c (columnRow w))
    {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7) {X : Cloud} (hX : IsConfiguration X)
    (hn : ¬Congruent X P) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hin : InCell (denominatorFor c) (intervalsFor c) X) : False := by
  have cap := ordinary_dot_cap_of_margin (by linarith only [lo]) hi hX hn hw (nonslab_margin hns hX hin)
    (nonslab_physical_floor hns hin)
  have hsl := nonslab_ordered_slack hns hX hin (fun i j h => (cap i j h).le)
  apply ordinary_window_family C9 hc hns lo hi hX hn hw hin
  exact fun w hwm => Ordinary.window_payment hc hwm (check w hwm) hX hsl

end Riesz10S3.Middle