import RieszProof.MatchingCertEnergy
import RieszProof.MatchingCertBandPrice
namespace Riesz10S3.MatchingCert
open Finset S3N10 N10Cert.EP2P2P2P2P2 Formula Middle
noncomputable section

/-- The exceptional five-disjoint-pairs branch of A14, with its actual
labeled harmonic cell, weak-competitor budgets and the ordinary-cell cap. -/
theorem matching_bandTarget_pos {X : Cloud} (hX : IsConfiguration X) (w : WeakBounds X)
    (cell : InCell 100 (ivE 0x4020010080040200100800402) X)
    (cap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) < 0.485) :
    0 < Moments.bandTarget 0.88 X := by
  have iv := matching_in_ivs cell
  have tri := matching_tri_bounds iv cap
  have strict := forty_residuals (dotEdge X) tri
  have paid := harmonic_pays_bases hX iv (fun t ht => by
    obtain ⟨z,u,v⟩ := tri t ht
    exact ⟨by linarith [z.2],by linarith [u.2],by linarith [v.2]⟩)
  have sep : Separated X := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [w.cap i j h]
    · rw [real_inner_comm]; linarith only [w.cap j i h]
  have cent := centroid_budget_of_weak_bounds hX (fun i j h => (w.cap i j h).le)
    w.harmonic.le w.centroid.le w.slack.le (fun i hi => (w.variance i hi).2.le)
  have moment := Moments.powerGap_nonneg hX.1 7 (by decide)
  rw [ordered_price_sum, price_total hX sep] at strict
  rw [band_row_identity]
  norm_num [eta,mu,beta,theta] at strict paid
  linarith only [strict,paid,cent,moment]

end
end Riesz10S3.MatchingCert
