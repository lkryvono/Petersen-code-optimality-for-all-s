import RieszProof.MatchingCert
import RieszProof.MatchingCertFormula
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Riesz10S3.MatchingCert
open CAP.Bernstein

abbrev Coefficients := List (List (List ℚ))

def coordinatePolys : Fin 3 → Coefficients :=
  ![[[[0, 1]]], [[[0], [1]]], [[[0]], [[1]]]]

def coefficients : Coefficients :=
  Formula.sectionEightNumerator.eval ratArithmetic.lift.lift.lift coordinatePolys

def vSlice (k : Nat) := coefficients[k]?.getD [[0]]
def uSlice (k j : Nat) := (vSlice k)[j]?.getD [0]
def coefficient (k j i : Nat) := (uSlice k j)[i]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficients_checked : coefficients.length ≤ 15 ∧
    (∀ k : Fin 15, (vSlice k).length ≤ 15) ∧
    (∀ k j : Fin 15, (uSlice k j).length ≤ 15) ∧
    ∀ k j i : Fin 15, coefficient k j i =
      ((coef params packed (i.val + 15 * (j.val + 15 * k.val)) : ℤ) : ℚ) / scale := by
  decide +kernel

private theorem rat_realizes : Realizes ratArithmetic (fun q : ℚ => (q : ℝ)) where
  rat _ := rfl
  add _ _ := Rat.cast_add _ _
  neg _ := Rat.cast_neg _
  mul _ _ := Rat.cast_mul _ _

noncomputable def eval3 (z u v : ℝ) : Coefficients → ℝ :=
  horner v (horner u (horner z fun q : ℚ => (q : ℝ)))

private theorem vars_eval (z u v : ℝ) :
    eval3 z u v ∘ coordinatePolys = ![z, u, v] := by
  funext i
  fin_cases i <;> simp [eval3, horner, coordinatePolys]

theorem expanded_eq (z u v : ℝ) :
    numerator z u v = Formula.sectionEightNumerator.value ![z, u, v] := by
  have eval_eq := Formula.eval_value (((rat_realizes.lift z).lift u).lift v)
    coordinatePolys Formula.sectionEightNumerator
  change eval3 z u v coefficients = Formula.sectionEightNumerator.value (eval3 z u v ∘ coordinatePolys) at eval_eq
  rw [vars_eval] at eval_eq
  rw [← eval_eq]
  obtain ⟨hk, hj, hi, hc⟩ := coefficients_checked
  rw [eval3, horner_sum _ _ ((rat_realizes.lift z).lift u) v 15 coefficients hk]
  unfold numerator pEval
  simp only [params, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk' => ?_
  change (∑ j ∈ Finset.range 15, _) = horner u _ (vSlice k) * v^k
  rw [horner_sum _ _ (rat_realizes.lift z) u 15 (vSlice k) (hj ⟨k, Finset.mem_range.mp hk'⟩),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj' => ?_
  change (∑ i ∈ Finset.range 15, _) = horner z _ (uSlice k j) * u ^ j * v ^ k
  rw [horner_sum _ _ rat_realizes z 15 (uSlice k j)
    (hi ⟨k, Finset.mem_range.mp hk'⟩ ⟨j, Finset.mem_range.mp hj'⟩), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have e := hc ⟨k, Finset.mem_range.mp hk'⟩ ⟨j, Finset.mem_range.mp hj'⟩ ⟨i, Finset.mem_range.mp hi'⟩
  change _ = (coefficient k j i : ℝ) * z ^ i * u ^ j * v ^ k
  simp only [params] at e
  rw [e, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  ring

theorem sectionEightNumerator_pos (z u v : ℝ)
    (hz : z ∈ Set.Icc (-86 / 100 : ℝ) (-78 / 100))
    (hu : u ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000))
    (hv : v ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000)) :
    0 < Formula.sectionEightNumerator.value ![z, u, v] :=
  (expanded_eq z u v) ▸ numerator_pos z u v hz hu hv

end Riesz10S3.MatchingCert
