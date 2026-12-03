import Subharmonic.CWPolynomial

/-! Sparse coefficient matching for large three-point witnesses. Sorting puts
monomials of the same exponent together. Checking a zero sum in every run
proves an equality of real polynomials. -/
namespace Subharmonic.CWFast
open CWPolynomial
abbrev Exponent := ℕ × ℕ × ℕ
def expOf (t : Term) : Exponent := (t.1,t.2.1,t.2.2.1)
def coeff (t : Term) : ℚ := t.2.2.2
def make (e : Exponent) (a : ℚ) : Term := (e.1,e.2.1,e.2.2,a)
noncomputable def mon (e : Exponent) (u v w : ℝ) := u^e.1*v^e.2.1*w^e.2.2

theorem evalTerm_eq (t : Term) (u v w : ℝ) :
    evalTerm t u v w = (coeff t : ℝ)*mon (expOf t) u v w := by
  simp [evalTerm, coeff, mon, expOf, mul_assoc]

private theorem eval_sum (p : Poly) (u v w : ℝ) :
    eval p u v w = (p.map (fun t => evalTerm t u v w)).sum := by
  induction p <;> simp_all [eval]

@[simp] theorem eval_append (p q : Poly) (u v w : ℝ) :
    eval (p ++ q) u v w = eval p u v w + eval q u v w := by simp [eval_sum]

def key (t : Term) : ℕ := t.1 + 32*t.2.1 + 1024*t.2.2.1

def runs (e : Exponent) (c : ℚ) : Poly → Bool
  | [] => c == 0
  | t :: ts => if e = expOf t then runs e (c + coeff t) ts
               else c == 0 && runs (expOf t) (coeff t) ts

theorem runs_sound (p : Poly) (e : Exponent) (c : ℚ) (hr : runs e c p = true)
    (u v w : ℝ) : (c:ℝ)*mon e u v w + eval p u v w = 0 := by
  induction p generalizing e c with
  | nil => simpa [eval, show c = 0 from beq_iff_eq.mp hr]
  | cons t p ih =>
    rw [runs] at hr
    by_cases he : e = expOf t
    · rw [if_pos he] at hr
      simpa only [eval, evalTerm_eq, ← he, Rat.cast_add, add_mul, add_assoc] using
        ih e (c+coeff t) hr
    · rw [if_neg he, Bool.and_eq_true, beq_iff_eq] at hr
      simp only [hr.1, Rat.cast_zero, zero_mul, zero_add, eval, evalTerm_eq]
      exact ih (expOf t) (coeff t) hr.2

/-- Partition by exponent bits. Structural recursion permits a pure kernel
decision even with thousands of terms. Leaves still compare all exponents. -/
def buckets : ℕ → Poly → Bool
  | 0, p => runs (0,0,0) 0 p
  | _+1, [] => true
  | n+1, t::ts =>
    let bit := fun m : Term => (key m).testBit n
    buckets n ((t::ts).filter bit) && buckets n ((t::ts).filter (fun m => !bit m))

theorem buckets_sound (n : ℕ) (p : Poly) (hb : buckets n p = true)
    (u v w : ℝ) : eval p u v w = 0 := by
  induction n generalizing p with
  | zero => simpa using runs_sound p (0,0,0) 0 hb u v w
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t ts =>
      let bit := fun m : Term => (key m).testBit n
      have h : buckets n ((t::ts).filter bit) = true ∧
          buckets n ((t::ts).filter (fun m => !bit m)) = true := by
        simpa only [buckets, Bool.and_eq_true, bit] using hb
      have eqn := ((List.filter_append_perm bit (t::ts)).map (fun i => evalTerm i u v w)).sum_eq
      exact (eval_sum _ _ _ _).trans (eqn.symm.trans
        ((eval_sum _ _ _ _).symm.trans (by rw [eval_append, ih _ h.1, ih _ h.2, add_zero])))

def equal (p q : Poly) := buckets 15 (p ++ scale (-1) q)
theorem equal_sound {p q : Poly} (h : equal p q = true) (u v w : ℝ) :
    eval p u v w = eval q u v w := by
  have hs := buckets_sound _ _ h u v w
  exact sub_eq_zero.mp (by simpa [← sub_eq_add_neg] using hs)

/-- Substitute monomials for variables. This includes all permutations and
the diagonal substitutions (u,u,1) needed to count the repeated indices. -/
def subst (p : Poly) (a b c : Exponent) : Poly := p.map fun t =>
  let (i,j,k,h) := t
  (i*a.1+j*b.1+k*c.1, i*a.2.1+j*b.2.1+k*c.2.1, i*a.2.2+j*b.2.2+k*c.2.2,h)

theorem eval_subst (p : Poly) (a b c : Exponent) (u v w : ℝ) :
    eval (subst p a b c) u v w = eval p (mon a u v w) (mon b u v w) (mon c u v w) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨i,j,k,h⟩ := t
    simp only [subst, List.map_cons, eval, evalTerm, mon, pow_add, pow_mul, mul_pow] at ih ⊢
    rw [ih]
    simp only [← pow_mul]
    ring_nf

end Subharmonic.CWFast
