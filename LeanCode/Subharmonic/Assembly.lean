import Subharmonic.Basic

/-! The final comparison uses the dichotomy between a marked pair and a capped
cloud. The local alternatives are proved independently of this order argument. -/
namespace Subharmonic
noncomputable section

/-- The sharp bound and equality classification, including repeated sites for
negative exponents. -/
def PentagonMinimum : Prop :=
  (∀ s : ℝ, Admissible s Q ∧ energy s Q = minimumValue s) ∧
  ∀ (s : ℝ), -2 < s → s < 2 → ∀ (X : Cloud), Admissible s X →
    minimumValue s ≤ energy s X ∧ (energy s X = minimumValue s ↔ Congruent X Q)

theorem assemble_minimum
    (ref : ∀ s : ℝ, Admissible s Q ∧ energy s Q = minimumValue s)
    (inv : ∀ (s : ℝ) (X : Cloud), Congruent X Q → energy s X = energy s Q)
    (strict : ∀ (s : ℝ), -2 < s → s < 2 → ∀ (X : Cloud), Admissible s X →
      ¬ Congruent X Q → energy s Q < energy s X) : PentagonMinimum :=
  ⟨ref, fun s hs ht X hX => by
    by_cases hc : Congruent X Q
    · exact ⟨((inv s X hc).trans (ref s).2).ge, ⟨fun _ => hc, fun _ => (inv s X hc).trans (ref s).2⟩⟩
    · exact let h := (ref s).2 ▸ strict s hs ht X hX hc
      ⟨le_of_lt h, ⟨fun e => False.elim (ne_of_gt h e), fun h' => False.elim (hc h')⟩⟩⟩

end
end Subharmonic
