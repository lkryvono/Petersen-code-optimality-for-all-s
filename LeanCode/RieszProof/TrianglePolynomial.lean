import CAP.Subdivision.BernSound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Riesz10S3.Triangle.Sparse
open Finset

/-- One signed coefficient and its three coordinate exponents. -/
structure Term where
  i : ℕ
  j : ℕ
  k : ℕ
  c : ℤ
deriving DecidableEq, Repr

noncomputable def termValue (t : Term) (x y z : ℝ) : ℝ := t.c*x^t.i*y^t.j*z^t.k

noncomputable def value : List Term → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | t::ts, x,y,z => termValue t x y z + value ts x y z

def single (t : Term) (i j k : ℕ) : ℤ :=
  if k = t.k then (if j = t.j then (if i = t.i then t.c else 0) else 0) else 0

def coefficient : List Term → ℕ → ℕ → ℕ → ℤ
  | [], _, _, _ => 0
  | t::ts, i,j,k => single t i j k + coefficient ts i j k

noncomputable def dense (n : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) : ℝ :=
  ∑ k ∈ range n, ∑ j ∈ range n, ∑ i ∈ range n, (c i j k : ℝ)*x^i*y^j*z^k

theorem dense_add (n : ℕ) (f g : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) :
    dense n (fun i j k => f i j k + g i j k) x y z = dense n f x y z + dense n g x y z := by
  simp [dense, add_mul, sum_add_distrib]

theorem dense_single (n : ℕ) (t : Term) (x y z : ℝ)
    (hi : t.i < n) (hj : t.j < n) (hk : t.k < n) :
    dense n (single t) x y z = termValue t x y z := by
  simp [dense, single, termValue, ite_mul, hi, hj, hk, apply_ite, sum_ite_irrel]

theorem dense_value (n : ℕ) (ts : List Term) (x y z : ℝ)
    (h : ∀ t ∈ ts, t.i<n ∧ t.j<n ∧ t.k<n) : dense n (coefficient ts) x y z = value ts x y z := by
  induction ts with
  | nil => simp [coefficient, dense, value]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.forall_mem_cons.mp h
    change dense n (fun i j k => single t i j k + coefficient ts i j k) x y z =
      termValue t x y z + value ts x y z
    rw [dense_add, dense_single _ _ _ _ _ ht.1 ht.2.1 ht.2.2, ih hts]

/-- Check the sparse monomial binding to every slot in a packed CAP polynomial. -/
theorem packed_value (P : CAP.Bernstein.Params) (b : ℕ) (ts : List Term)
    (hslots : ∀ (i j k : Fin (P.n+1)), CAP.Bernstein.coef P b
      (i.val + (P.n+1)*(j.val+(P.n+1)*k.val)) = coefficient ts i j k)
    (fits : ∀ t ∈ ts, t.i<P.n+1 ∧ t.j<P.n+1 ∧ t.k<P.n+1) (x y z : ℝ) :
    CAP.Bernstein.pEval P b x y z = value ts x y z := by
  rw [← dense_value (P.n+1) ts x y z fits]
  apply sum_congr rfl; intro k hk; apply sum_congr rfl; intro j hj; apply sum_congr rfl; intro i hi
  exact congrArg (fun v : ℤ => (v:ℝ)*x^i*y^j*z^k)
    (hslots ⟨i, mem_range.mp hi⟩ ⟨j, mem_range.mp hj⟩ ⟨k, mem_range.mp hk⟩)

end Riesz10S3.Triangle.Sparse
