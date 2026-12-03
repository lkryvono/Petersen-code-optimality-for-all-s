import RieszProof.Attainment
import RieszProof.Endpoint
import RieszProof.Reference

noncomputable section
namespace Riesz10S3

/-- A globally minimizing admissible configuration for the energy E_s. -/
def Minimizes (s : ℝ) (X : Cloud) : Prop :=
  IsConfiguration X ∧ ∀ Y, IsConfiguration Y → energy s X ≤ energy s Y

/-- Classification of all minimizers at the manuscript's half-exponent p. -/
def PetersenAt (p : ℝ) : Prop := ∀ X, Minimizes (2*p) X → Congruent X P

/-- The five analytic ranges in Blueprint A20. -/
structure RangeClassifications : Prop where
  collar : ∀ p : ℝ, 1 < p → p ≤ 201/200 → PetersenAt p
  middle : ∀ p : ℝ, 201/200 ≤ p → p ≤ 27/10 → PetersenAt p
  shell : ∀ p : ℝ, 27/10 ≤ p → p ≤ 61/20 → PetersenAt p
  bridge : ∀ p : ℝ, 61/20 ≤ p → p ≤ 15/4 → PetersenAt p
  tail : ∀ p : ℝ, 15/4 ≤ p → PetersenAt p

theorem RangeClassifications.classify (h : RangeClassifications) (p : ℝ) (hp : 1 < p) :
    PetersenAt p :=
  if h₁ : p ≤ 201/200 then h.collar p hp h₁
  else if h₂ : p ≤ 27/10 then h.middle p (le_of_not_ge h₁) h₂
  else if h₃ : p ≤ 61/20 then h.shell p (le_of_not_ge h₂) h₃
  else if h₄ : p ≤ 15/4 then h.bridge p (le_of_not_ge h₃) h₄
  else h.tail p (le_of_not_ge h₄)

/-- From existence and classification of global minimizers to the sharp pointwise bound
and its equality case, including the converse for the entire orthogonal orbit. -/
theorem sharp_of_classification {s : ℝ} (hs : 0 < s)
    (hclass : ∀ X, Minimizes s X → Congruent X P) (X : Cloud) (hX : IsConfiguration X) :
    energy s P ≤ energy s X ∧ (energy s X = energy s P ↔ Congruent X P) :=
  let ⟨Y, hY, hmin⟩ := exists_energy_minimizer hs harmonic_endpoint.1
  have hy : energy s Y = energy s P := energy_eq_of_congruent s hs.ne' (hclass Y ⟨hY, hmin⟩)
  ⟨hy ▸ hmin X hX,
   fun hx => hclass X ⟨hX, fun Z hz => hx.trans_le (hy ▸ hmin Z hz)⟩,
   energy_eq_of_congruent s hs.ne'⟩

end Riesz10S3
