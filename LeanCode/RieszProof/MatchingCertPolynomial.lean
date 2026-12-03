import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exact coefficient expansion for the rational trivariate polynomial in
the five-matching certificate. Lists store coefficients in ascending order. -/

namespace Riesz10S3.MatchingCert

structure Arithmetic (α : Type) where
  rat : ℚ → α
  add : α → α → α
  neg : α → α
  mul : α → α → α

def ratArithmetic : Arithmetic ℚ := ⟨id, (· + ·), Neg.neg, (· * ·)⟩

structure Realizes {α : Type} (A : Arithmetic α) (f : α → ℝ) : Prop where
  rat : ∀ q, f (A.rat q) = (q : ℝ)
  add : ∀ x y, f (A.add x y) = f x + f y
  neg : ∀ x, f (A.neg x) = -f x
  mul : ∀ x y, f (A.mul x y) = f x * f y

def addCoeffs (A : Arithmetic α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => A.add x y :: addCoeffs A xs ys

def mulCoeffs (A : Arithmetic α) : List α → List α → List α
  | [], _ => []
  | x :: xs, ys => addCoeffs A (ys.map (A.mul x)) (A.rat 0 :: mulCoeffs A xs ys)

def Arithmetic.lift (A : Arithmetic α) : Arithmetic (List α) :=
  ⟨fun q => [A.rat q], addCoeffs A, fun xs => xs.map A.neg, mulCoeffs A⟩

noncomputable def horner (x : ℝ) (f : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: xs => f a + x * horner x f xs

private theorem horner_add {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f) (t : ℝ) :
    ∀ xs ys, horner t f (addCoeffs A xs ys) = horner t f xs + horner t f ys
  | [], _ => by simp [addCoeffs, horner]
  | _ :: _, [] => by simp [addCoeffs, horner]
  | x :: xs, y :: ys => by
    simp only [addCoeffs, horner, h.add, horner_add h t xs ys, mul_add]
    ac_rfl

private theorem horner_map (f : α → ℝ) (g : α → α) (s t : ℝ)
    (h : ∀ a, f (g a) = s * f a) :
    ∀ xs, horner t f (xs.map g) = s * horner t f xs
  | [] => by simp [horner]
  | a :: xs => by
    simp only [List.map_cons, horner, h, horner_map f g s t h xs]
    ring

private theorem horner_mul {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f) (t : ℝ) :
    ∀ xs ys, horner t f (mulCoeffs A xs ys) = horner t f xs * horner t f ys
  | [], _ => by simp [mulCoeffs, horner]
  | x :: xs, ys => by
    simp only [mulCoeffs, horner_add h, horner_map f (A.mul x) (f x) t (h.mul x),
      horner, h.rat, Rat.cast_zero, zero_add, horner_mul h t xs ys]
    ring

theorem Realizes.lift {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f) (t : ℝ) :
    Realizes A.lift (horner t f) where
  rat q := by simp [Arithmetic.lift, horner, h.rat]
  add := horner_add h t
  neg xs := by simpa [Arithmetic.lift] using horner_map f A.neg (-1) t (by simp [h.neg]) xs
  mul := horner_mul h t

theorem horner_sum (A : Arithmetic α) (f : α → ℝ) (h : Realizes A f) (t : ℝ) :
    ∀ (n : ℕ) (xs : List α), xs.length ≤ n →
      horner t f xs = ∑ i ∈ Finset.range n, f (xs[i]?.getD (A.rat 0)) * t ^ i
  | 0, [], _ => by simp [horner]
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, [], _ => by simp [horner, h.rat]
  | n + 1, x :: xs, hlen => by
    rw [Finset.sum_range_succ', horner, horner_sum A f h t n xs (by simpa using hlen)]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, pow_zero,
      mul_one, Finset.mul_sum, pow_succ]
    rw [add_comm]
    exact congrArg (· + f x) (Finset.sum_congr rfl fun i _ => by ring)

end Riesz10S3.MatchingCert
