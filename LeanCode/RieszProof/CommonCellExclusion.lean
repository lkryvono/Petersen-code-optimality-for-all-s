import RieszProof.CommonCellRows
import RieszProof.OrdinaryBand

/-! Exclusion of all 46 common nonslab graphs in the upper middle interval. -/
noncomputable section
namespace Riesz10S3.Middle
open S3N10 CellCert Moments

theorem common_exclusion {y : ℝ} (lo : 0.18 ≤ y) (hi : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) {c : Cell} (hc : c ∈ commonCells)
    (hin : InCell (denominatorFor c) (intervalsFor c) X) (hcell : InOrdinaryCell X)
    (floor : ∀ i j, i≠j → -43/50 < inner ℝ (X i) (X j)) : False := by
  have cap := ordinary_dot_cap (by linarith : 0.005≤y) hi hX hn hw hcell floor
  have weak := weak_competitor_budget_of_le305 (by linarith : 1<1+y) (by linarith) hX hw hn
  have cent := centroid_budget_of_weak_bounds hX (fun i j hij => (weak.cap i j hij).le)
    weak.harmonic.le weak.centroid.le weak.slack.le (fun u hu => (weak.variance u hu).2.le)
  have pos := common_target_positive hc hX (sep_of_weak weak) hin (fun i j hij => (cap i j hij.ne).le) cent
  exact (upper_target_budget lo hi hX hn hw hcell floor).not_gt pos

#print axioms common_exclusion
end Riesz10S3.Middle
