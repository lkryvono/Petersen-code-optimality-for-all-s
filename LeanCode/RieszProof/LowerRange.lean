import RieszProof.MiddleAssembly
import RieszProof.ScalarCorePrices
import RieszProof.MiddleLowerFamily
import RieszProof.OrdinaryPaymentBridge

noncomputable section
namespace Riesz10S3.Middle
open CellCert

/-- The finite identities tying the 15 fixed price rows to the original harmonic arrays. -/
def FixedRowBindings : Prop := ∀ c ∈ lowerFixed ++ [.EP5P2],
  Ordinary.PhysicalRowOK c (fixedData c).1

theorem lower_classify_at {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18)
    (lower : ∀ X : Cloud, Minimizes (2*(1+y)) X → InSlab X ∨ InOrdinaryCell X → Congruent X P) :
    PetersenAt (1+y) := by
  intro X hm
  by_contra hn
  have wh := hm.2 P harmonic_endpoint.1
  have weak := weak_competitor_budget_of_le305 (by linarith : 1<1+y) (by linarith) hm.1 wh hn
  obtain ⟨σ, cases⟩ := middle_cover X hm.1.1 (sep_of_weak weak)
  have rel := minimizer_relabel (by linarith : 2*(1+y)≠0) hm σ
  apply hn
  apply congruent_unlabel (σ:=σ)
  rcases cases with ⟨_, hslab⟩ | ⟨floor, hcell | hcore⟩
  · exact lower _ rel (Or.inl hslab)
  · exact lower _ rel (Or.inr hcell)
  · have hu : y ≤ 1.7 := by linarith
    exact core_exclusion lo hu (ScalarBivar.corePrices lo hu) rel.1 (rel.2 P harmonic_endpoint.1) floor hcore

theorem initial_middle_of_fixed (fixed : FixedRowBindings) {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.10) :
    PetersenAt (1+y) := by
  apply lower_classify_at lo (by linarith only [hi])
  intro X hm cell
  exact lower_first_tenth_of_payments lo hi hm.1 hm.2 cell
    (fun c hc hin => Ordinary.fixed_payment_of_ok hc (fixed c hc) hm.1 hin)

end Riesz10S3.Middle
