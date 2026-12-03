import RieszProof.MiddleLowerFamily
import RieszProof.MiddleAssembly
import RieszProof.ScalarCorePrices
import RieszProof.OrdinaryPaymentBridge
import RieszProof.OrdinaryEP5FirstPhysical

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments WindowPoly

/-- The only finite input to the fixed-row payment is the original-column/charge
correspondence. The original harmonic patterns supply their triangle slack. -/
theorem fixed_payment_checked {c : Cell} (hc : c ∈ lowerFixed ++ [.EP5P2])
    (hOK : Ordinary.PhysicalRowOK c (fixedData c).1)
    {X : Cloud} (hX : IsConfiguration X) (hin : InCell (denominatorFor c) (intervalsFor c) X) :
    FixedPayment c X := by
  exact Ordinary.fixed_payment_of_ok hc hOK hX hin

theorem ep5_window_payment {X : Cloud} (hX : IsConfiguration X)
    (hin : InCell (denominatorFor .EP5P2) (intervalsFor .EP5P2) X) : WindowPayment .EP5P2 ep5First X := by
  apply Ordinary.window_payment (by decide +kernel) ep5First_registered.1
    Ordinary.ep5_first_window_physical_ok hX
  simpa only [reserve, Rat.cast_zero, mul_zero] using Ordinary.zero_slack .EP5P2 X hX hin

theorem lower_from_physical_registry
    (fixedOK : ∀ c ∈ lowerFixed ++ [.EP5P2], Ordinary.PhysicalRowOK c (fixedData c).1)
    (prices : ∀ (t : Fin Cell.EP5P2.cert.nt) (u : Bool), Price .EP5P2 ep5First t u)
    {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    (hcell : InSlab X ∨ InOrdinaryCell X) : Congruent X P :=
  lower_family_of_payments lo hi hX hmin hcell (fun c hc hin => fixed_payment_checked hc (fixedOK c hc) hX hin)
    prices (ep5_window_payment hX)


/-- Under the finite source-row bindings, the interval 1 < p ≤ 1.10 is
entirely independent of the C9 bivariate signs. -/
theorem first_tenth_all_cells
    (fixedOK : ∀ c ∈ lowerFixed ++ [.EP5P2], Ordinary.PhysicalRowOK c (fixedData c).1)
    {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.1) {X : Cloud} (hm : Minimizes (2*p) X) : Congruent X P := by
  by_cases collar : p ≤ 1.005
  · exact collar_minimizer hp collar hm.1 hm.2
  let y := p-1
  have lo : 0.005 ≤ y := by dsimp [y]; linarith only [lt_of_not_ge collar]
  have hi : y ≤ 0.10 := by dsimp [y]; linarith only [hu]
  have hi' := hi.trans (by norm_num : (0.10 : ℝ) ≤ 1.7)
  have he : p = 1+y := by dsimp [y]; ring
  by_contra hn
  have hwb := weak_competitor_budget_of_le305 hp (by linarith only [hu]) hm.1 (hm.2 P harmonic_endpoint.1) hn
  obtain ⟨σ,dom⟩ := middle_cover X hm.1.1 (sep_of_weak hwb)
  have hrel := minimizer_relabel (by linarith : (2*p) ≠ 0) hm σ
  rw [he] at hrel
  have hbad : ¬Congruent (X ∘ σ) P := fun h => hn (congruent_unlabel h)
  have small (hcell : InSlab (X ∘ σ) ∨ InOrdinaryCell (X ∘ σ)) : False :=
    hbad (lower_first_tenth_of_payments lo hi hrel.1 hrel.2 hcell
      (fun c hc h => fixed_payment_checked hc (fixedOK c hc) hrel.1 h))
  rcases dom with slab | ⟨hf, ord | core⟩
  · exact small (Or.inl slab.2)
  · exact small (Or.inr ord)
  · exact hbad (core_exclusion lo hi' (ScalarBivar.corePrices lo hi') hrel.1 (hrel.2 P harmonic_endpoint.1) hf core)

end Riesz10S3.Middle