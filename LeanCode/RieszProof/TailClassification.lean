import RieszProof.TailCloud
import RieszProof.GramRigidity
import RieszProof.Assembly
import RieszProof.VerifiedPowers

/-! Classification and the sharp formula on the unbounded exponent interval. -/
noncomputable section
namespace Riesz10S3.Tail

theorem petersenAt {p : ℝ} (hp : 15/4 ≤ p) : PetersenAt p := by
  intro X hmin
  have weak := gap_nonpos_of_weak hmin.1 (hmin.2 P harmonic_endpoint.1)
  obtain ⟨hc, hdist⟩ := weak_two_distances hmin.1 hp
    (Moments.powerGap_nonneg hmin.1.1) weak
  exact congruent_P_of_centered_two_distance hmin.1 hc hdist

theorem sharp_on_tail {s : ℝ} (hs : 15/2 ≤ s) (X : Cloud) (hX : IsConfiguration X) :
    let M := 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)
    M ≤ energy s X ∧ (energy s X = M ↔ Congruent X P) := by
  have h := petersenAt (p := s/2) (by linarith)
  have hclass : ∀ X : Cloud, Minimizes s X → Congruent X P := by
    simpa only [PetersenAt, show 2*(s/2)=s by ring] using h
  simpa only [energy_P] using sharp_of_classification (by linarith) hclass X hX

#print axioms petersenAt
#print axioms sharp_on_tail
end Riesz10S3.Tail
