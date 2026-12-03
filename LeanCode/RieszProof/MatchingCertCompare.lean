import RieszProof.MatchingCertIdentity
import Mathlib.Tactic.FinCases

/-! Exact symbolic polynomial equality for Section 8's comparisons with
the original harmonic data. -/

namespace Riesz10S3.MatchingCert
noncomputable section

private def trim (zero : α → Bool) : List α → List α
  | [] => []
  | x::xs =>
    let ys := trim zero xs
    if ys.isEmpty && zero x then [] else x::ys

private theorem eval_trim (zero : α → Bool) (f : α → ℝ) (hz : ∀ a, zero a = true → f a = 0)
    (t : ℝ) : ∀ xs, horner t f (trim zero xs) = horner t f xs
  | [] => rfl
  | a::xs => by
    rw [trim]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨he,ha⟩ := h
      have empty : trim zero xs = [] := List.isEmpty_iff.mp he
      have ih := eval_trim zero f hz t xs
      rw [empty] at ih
      simp [horner, hz _ ha, ← ih]
    · simp [horner, eval_trim zero f hz t xs]

private theorem eval_map (f : β → ℝ) (g : α → β) (t : ℝ) :
    ∀ xs, horner t f (xs.map g) = horner t (f ∘ g) xs
  | [] => rfl
  | a::xs => by simp [horner, eval_map f g t xs]

def canonicalRow (xs : List ℚ) := trim (· == 0) xs
def canonicalPlane (ys : List (List ℚ)) := trim List.isEmpty (ys.map canonicalRow)
def canonical (zs : Coefficients) := trim List.isEmpty (zs.map canonicalPlane)

private theorem canonical_sound (z u v : ℝ) (p : Coefficients) :
    eval3 z u v (canonical p) = eval3 z u v p := by
  let f : ℚ → ℝ := fun q => q
  have eh {α : Type} (F : α → ℝ) (t : ℝ) (a : List α) (h : a.isEmpty = true) :
      horner t F a = 0 := by rw [List.isEmpty_iff.mp h]; rfl
  have row : horner z f ∘ canonicalRow = horner z f := by
    funext r
    exact eval_trim _ _ (fun a h => by simpa [f, beq_iff_eq.mp h]) z r
  have plane : horner u (horner z f) ∘ canonicalPlane = horner u (horner z f) := by
    funext p
    change horner u (horner z f) (trim List.isEmpty _) = _
    rw [eval_trim _ _ (eh f z), eval_map, row]
  change horner v (horner u (horner z f)) (trim List.isEmpty _) = _
  rw [eval_trim _ _ (eh (horner z f) u), eval_map, plane]
  rfl

def compileFormula (p : Formula) : Coefficients :=
  canonical (p.eval ratArithmetic.lift.lift.lift coordinatePolys)

theorem compiled_value (x : Fin 3 → ℝ) (p : Formula) :
    eval3 (x 0) (x 1) (x 2) (compileFormula p) = p.value x := by
  let f : ℚ → ℝ := fun q => q
  have qr : Realizes ratArithmetic f :=
    ⟨fun _ => rfl, fun a b => Rat.cast_add a b, fun a => Rat.cast_neg a, fun a b => Rat.cast_mul a b⟩
  have h := Formula.eval_value (((qr.lift (x 0)).lift (x 1)).lift (x 2)) coordinatePolys p
  have ids : eval3 (x 0) (x 1) (x 2) ∘ coordinatePolys = x := by
    funext i
    fin_cases i <;> simp [eval3, horner, coordinatePolys]
  rw [compileFormula, canonical_sound]
  change _ = p.value x
  change _ = p.value (eval3 (x 0) (x 1) (x 2) ∘ coordinatePolys) at h
  rw [ids] at h
  exact h

theorem eq_of_compiled (a b : Formula) (h : compileFormula a = compileFormula b) (x : Fin 3 → ℝ) :
    a.value x = b.value x := by rw [← compiled_value x a, ← compiled_value x b, h]

end
end Riesz10S3.MatchingCert
