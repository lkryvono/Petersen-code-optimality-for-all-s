import RieszProof.VerifiedCertificates
import RieszProof.Assembly
import RieszProof.LastWindowCertificates
import RieszProof.OrdinaryWindowPhysical
import RieszProof.MiddleCollarTheorem
import RieszProof.MiddleLowerComplete
import RieszProof.MiddleShellTheorem
import RieszProof.BridgeClassification
import RieszProof.TailClassification

/-! # Riesz minimizers for ten distinct points of the unit three-sphere -/

noncomputable section
namespace Riesz10S3

/-- The statement of Theorem 1 in the manuscript. -/
def TheoremOne : Prop :=
  IsConfiguration P ∧ IsConfiguration Q ∧ ¬ Congruent P Q ∧
  (∀ s : ℝ, 2 < s →
    let M := 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)
    ∀ X : Cloud, IsConfiguration X →
      M ≤ energy s X ∧ (energy s X = M ↔ Congruent X P)) ∧
  (∀ X : Cloud, IsConfiguration X →
    45 / 2 ≤ energy 2 X ∧
      (energy 2 X = 45 / 2 ↔ Congruent X P ∨ Congruent X Q))

/-- A20. The harmonic endpoint is unconditional. The five range hypotheses concern
only the classification of global minimizers for s > 2. -/
theorem riesz_minimizers_of_ranges (ranges : RangeClassifications) : TheoremOne :=
  let h := harmonic_endpoint
  ⟨h.1, h.2.1, h.2.2.1, fun s hs X hX => by
    simpa only [energy_P] using sharp_of_classification (s := s) (by linarith)
      (by simpa only [PetersenAt, show 2 * (s / 2) = s by ring]
           using ranges.classify (s / 2) (by linarith)) X hX,
   h.2.2.2⟩

/-- At small positive distance above the harmonic endpoint, the only minimizers are Petersen copies. -/
theorem petersen_on_collar {p : ℝ} (hl : 1 < p) (hu : p ≤ 201/200) : PetersenAt p :=
  fun _ h => Middle.collar_minimizer hl (by linarith) h.1 h.2

theorem petersen_on_shell {p : ℝ} (hl : 27/10 ≤ p) (hu : p ≤ 61/20) : PetersenAt p :=
  fun _ h => Middle.shell_minimizer_of_seven (by linarith) (by linarith) h.1
    (h.2 P harmonic_endpoint.1) (Moments.powerGap_nonneg h.1.1 7 (by decide))

/-- Sharp pointwise energy and full equality classification outside the middle interval. -/
theorem sharp_on_outer_ranges {s : ℝ} (h : (2<s ∧ s≤59/25) ∨ 27/5 ≤ s)
    (X : Cloud) (hX : IsConfiguration X) :
    let M := 15*(10/3:ℝ)^(-s/2) + 30*(5/3:ℝ)^(-s/2)
    M ≤ energy s X ∧ (energy s X = M ↔ Congruent X P) := by
  have hpos : 0 < s := by rcases h with hh | hh <;> linarith
  have hclass : PetersenAt (s/2) := by
    rcases h with hsmall | hlarge
    · exact fun _ hm => Middle.minimizer_through_118 (by linarith only [hsmall.1]) (by linarith only [hsmall.2]) hm
    · by_cases h₁ : s/2 ≤ 61/20
      · exact petersen_on_shell (by linarith) h₁
      · by_cases h₂ : s/2 ≤ 15/4
        · exact Bridge.petersenAt (by linarith) h₂
        · exact Tail.petersenAt (by linarith)
  have hex : ∀ X, Minimizes s X → Congruent X P := by
    simpa only [PetersenAt, show 2*(s/2) = s by ring] using hclass
  simpa only [energy_P] using sharp_of_classification hpos hex X hX

/-- Final assembly with the sole remaining half-exponent range passed explicitly. -/
theorem riesz_minimizers_of_middle
    (middle : ∀ p : ℝ, 201/200 ≤ p → p ≤ 27/10 → PetersenAt p) : TheoremOne :=
  riesz_minimizers_of_ranges ⟨fun _ => petersen_on_collar, middle, fun _ => petersen_on_shell,
    fun _ => Bridge.petersenAt, fun _ => Tail.petersenAt⟩

/-- The whole analytic proof of Theorem 1, assuming only the stated finite
certificate interfaces. In particular there is no unproved analytic range hypothesis. -/
theorem riesz_minimizers_of_certificates (C : Middle.MiddleCertificates) : TheoremOne :=
  riesz_minimizers_of_middle (Middle.classify_from_certificates C)

/-- Only C9 endpoint positivity and the original row-coefficient bindings are
parameters here. All other certificate and analytic steps have been applied. -/
theorem riesz_minimizers_of_window_checks (rows : Middle.CertifiedPhysicalWindows)
    (prices : Middle.CertifiedWindowPrices) : TheoremOne :=
  riesz_minimizers_of_certificates (middleCertificates_of_window_checks rows prices)

/-- The complete minimum and equality classification from just C9's real
polynomial endpoint inequalities. The original physical row bindings are checked. -/
theorem riesz_minimizers_of_window_prices (prices : Middle.CertifiedWindowPrices) : TheoremOne :=
  riesz_minimizers_of_window_checks Ordinary.window_physical_ok prices

#print axioms riesz_minimizers_of_window_prices
#print axioms riesz_minimizers_of_window_checks
#print axioms riesz_minimizers_of_certificates
#print axioms sharp_on_outer_ranges
#print axioms riesz_minimizers_of_middle

#print axioms harmonic_endpoint
#print axioms exists_energy_minimizer
#print axioms energy_P
#print axioms riesz_minimizers_of_ranges

/-- Theorem 1, with the analytic comparison and all finite certificates discharged. -/
theorem riesz_minimizers : TheoremOne :=
  riesz_minimizers_of_certificates verifiedMiddleCertificates

#print axioms riesz_minimizers

end Riesz10S3
