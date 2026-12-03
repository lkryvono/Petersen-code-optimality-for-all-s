import RieszProof.MiddleWindowDispatch
import RieszProof.CommonCellExclusion
import RieszProof.MatchingCertTarget

/-! Dispatch the entire upper nonslab list, including its two exceptional graphs. -/
noncomputable section
namespace Riesz10S3.Middle
open S3N10 CellCert Moments

private theorem split_nonslab {c : Cell} (hc : c ∈ nonslab) :
    c ∈ commonCells ∨ c = .EP2P2P2P2P2 ∨ c ∈ windowCells := by
  have h : ∀ c : Cell, c ∈ nonslab → c ∈ commonCells ∨ c = .EP2P2P2P2P2 ∨ c ∈ windowCells := by
    intro d
    cases d <;> decide +kernel
  exact h c hc

/-- A14 from the C9 prices and the retained harmonic square bounds. All fixed-target and
matching cases, including the actual cap on every physical pair, are discharged here. -/
theorem upper_ordinary_exclusion (C9 : CertifiedWindowPrices) {y : ℝ}
    (lo : 0.18 ≤ y) (hi : y ≤ 1.7) {X : Cloud} (hX : IsConfiguration X)
    (hn : ¬Congruent X P) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (hcell : InOrdinaryCell X) (floor : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j))
    (pay : ∀ c ∈ nonslab, c ∈ windowCells → InCell (denominatorFor c) (intervalsFor c) X →
      ∀ w ∈ windows c, WindowPayment c w X) : False := by
  obtain ⟨c,hc,hin⟩ := ordinary_registered hcell
  rcases split_nonslab hc with hcommon | rfl | hwin
  · exact common_exclusion lo hi hX hn hw hcommon hin hcell floor
  · have hcap := ordinary_dot_cap (by linarith : 0.005≤y) hi hX hn hw hcell floor
    have bounds := weak_competitor_budget_of_le305 (by linarith : 1<1+y) (by linarith) hX hw hn
    exact (upper_target_budget lo hi hX hn hw hcell floor).not_gt
      (MatchingCert.matching_bandTarget_pos hX bounds hin (fun i j hij => hcap i j hij.ne))
  · have startle : (start c:ℝ) ≤ y := by
      have h : ∀ d : Cell, start d ≤ (18/100:ℚ) := by intro d; cases d <;> decide +kernel
      have hr := (Rat.cast_le (K:=ℝ)).mpr (h c)
      norm_num at hr
      linarith
    have hcap := ordinary_dot_cap (by linarith : 0.005≤y) hi hX hn hw hcell floor
    exact registered_window_exclusion C9 hwin hX hn hin (fun i j hij => (hcap i j hij.ne).le)
      (by linarith) hi startle hw (pay c hc hwin hin)

end Riesz10S3.Middle
