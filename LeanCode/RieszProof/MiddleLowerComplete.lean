import RieszProof.MiddleLowerVerified
import RieszProof.CellWindowProofs.EP5P2W0

namespace Riesz10S3.Middle
open CellCert WindowPoly

/-- The verified EP5P2 first window completes every lower noncore exclusion in A13. -/
theorem lower_noncore : LowerExclusion := lower_noncore_from_ep5 EP5P2W0.proved.positive

/-- All A13 minimizers, including both cores, without any window or payment inputs. -/
theorem minimizer_through_118 {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.18) {X : Cloud}
    (hm : Minimizes (2*p) X) : Congruent X P := by
  by_cases h110 : p ≤ 1.1
  · exact minimizer_through_110 hp h110 hm
  let y := p-1
  have lo : 0.005 ≤ y := by dsimp [y]; linarith only [lt_of_not_ge h110]
  have hi : y ≤ 0.18 := by dsimp [y]; linarith only [hu]
  have hi' := hi.trans (by norm_num : (0.18 : ℝ) ≤ 1.7)
  have e : p = 1+y := by dsimp [y]; ring
  by_contra hn
  have wb := weak_competitor_budget_of_le305 hp (by linarith only [hu]) hm.1 (hm.2 P harmonic_endpoint.1) hn
  obtain ⟨σ,dom⟩ := middle_cover X hm.1.1 (sep_of_weak wb)
  have mr := minimizer_relabel (by linarith : (2*p) ≠ 0) hm σ
  rw [e] at mr
  have bad : ¬Congruent (X ∘ σ) P := fun h => hn (congruent_unlabel h)
  rcases dom with slab | ⟨hf, ord | core⟩
  · exact lower_noncore y lo hi _ mr bad (Or.inl slab.2)
  · exact lower_noncore y lo hi _ mr bad (Or.inr ord)
  · exact bad (core_exclusion lo hi' (ScalarBivar.corePrices lo hi') mr.1 (mr.2 P harmonic_endpoint.1) hf core)

#print axioms lower_noncore
#print axioms minimizer_through_118
end Riesz10S3.Middle