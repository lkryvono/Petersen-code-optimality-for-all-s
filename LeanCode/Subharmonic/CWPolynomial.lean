import Mathlib.Tactic

/-! Exact sparse polynomial arithmetic for the three-point certificates.
A term is (u-exponent, v-exponent, w-exponent, rational coefficient).
The arithmetic collects equal monomials and drops zero coefficients.
Each operation comes with its interpretation over the reals. -/
namespace Subharmonic.CWPolynomial
abbrev Term := ℕ × ℕ × ℕ × ℚ
abbrev Poly := List Term

def term (i j k : ℕ) (c : ℚ) : Term := (i,j,k,c)
noncomputable def evalTerm (t : Term) (u v w : ℝ) : ℝ :=
  (t.2.2.2 : ℝ) * u^t.1 * v^t.2.1 * w^t.2.2.1
noncomputable def eval : Poly → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | t :: ts, u, v, w => evalTerm t u v w + eval ts u v w

def insertTerm (i j k : ℕ) (c : ℚ) : Poly → Poly
  | [] => if c = 0 then [] else [(i,j,k,c)]
  | (a,b,d,q) :: ts => if i = a ∧ j = b ∧ k = d then
      if c + q = 0 then ts else (a,b,d,c+q) :: ts
    else (a,b,d,q) :: insertTerm i j k c ts

theorem eval_insertTerm (i j k : ℕ) (c : ℚ) (p : Poly) (u v w : ℝ) :
    eval (insertTerm i j k c p) u v w = evalTerm (i,j,k,c) u v w + eval p u v w := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm, h, eval, evalTerm, *]
  | cons hd p ih =>
    obtain ⟨a,b,d,q⟩ := hd
    by_cases h : i = a ∧ j = b ∧ k = d
    · obtain ⟨rfl,rfl,rfl⟩ := h
      by_cases hc : c + q = 0
      · have hq : q = -c := by linarith
        simp [insertTerm, hc, eval, evalTerm, hq] <;> ring
      · simp [insertTerm, hc, eval, evalTerm] <;> ring
    · simp only [insertTerm, if_neg h, eval, ih]
      ring

def add : Poly → Poly → Poly
  | [], q => q
  | (i,j,k,c) :: p, q => insertTerm i j k c (add p q)

@[simp] theorem eval_add (p q : Poly) (u v w : ℝ) :
    eval (add p q) u v w = eval p u v w + eval q u v w := by
  induction p with
  | nil => simp [add, eval]
  | cons t p ih => simp only [add, eval_insertTerm, ih, eval, add_assoc]

def scale (c : ℚ) (p : Poly) : Poly :=
  p.map fun t => (t.1,t.2.1,t.2.2.1,c*t.2.2.2)
@[simp] theorem eval_scale (c : ℚ) (p : Poly) (u v w : ℝ) :
    eval (scale c p) u v w = (c:ℝ)*eval p u v w := by
  induction p <;> simp_all [scale, eval, evalTerm, mul_add, mul_assoc]

def sub (p q : Poly) : Poly := add p (scale (-1) q)
@[simp] theorem eval_sub (p q : Poly) (u v w : ℝ) :
    eval (sub p q) u v w = eval p u v w - eval q u v w := by simp [sub, sub_eq_add_neg]

def mulTerm (t : Term) (q : Poly) : Poly :=
  q.map fun s => (t.1+s.1,t.2.1+s.2.1,t.2.2.1+s.2.2.1,t.2.2.2*s.2.2.2)
theorem eval_mulTerm (t : Term) (q : Poly) (u v w : ℝ) :
    eval (mulTerm t q) u v w = evalTerm t u v w * eval q u v w := by
  induction q <;> simp_all [mulTerm, eval, evalTerm, pow_add] <;> ring

def mul : Poly → Poly → Poly
  | [], _ => []
  | t :: ts, q => add (mulTerm t q) (mul ts q)
@[simp] theorem eval_mul (p q : Poly) (u v w : ℝ) :
    eval (mul p q) u v w = eval p u v w * eval q u v w := by
  induction p <;> simp_all [mul, eval, eval_mulTerm, add_mul]

def const (c : ℚ) : Poly := [(0,0,0,c)]
def X : Poly := [(1,0,0,1)]
def Y : Poly := [(0,1,0,1)]
def Z : Poly := [(0,0,1,1)]
@[simp] theorem eval_const (c : ℚ) (u v w : ℝ) : eval (const c) u v w = c := by simp [const, eval, evalTerm]
@[simp] theorem eval_X (u v w : ℝ) : eval X u v w = u := by simp [X, eval, evalTerm]
@[simp] theorem eval_Y (u v w : ℝ) : eval Y u v w = v := by simp [Y, eval, evalTerm]
@[simp] theorem eval_Z (u v w : ℝ) : eval Z u v w = w := by simp [Z, eval, evalTerm]

def pow (p : Poly) : ℕ → Poly
  | 0 => const 1
  | n+1 => mul (pow p n) p
@[simp] theorem eval_pow (p : Poly) (n : ℕ) (u v w : ℝ) :
    eval (pow p n) u v w = (eval p u v w)^n := by induction n <;> simp [pow, pow_succ, *]

def compose (p a b c : Poly) : Poly :=
  p.foldr (fun t r => add (scale t.2.2.2
    (mul (mul (pow a t.1) (pow b t.2.1)) (pow c t.2.2.1))) r) []
@[simp] theorem eval_compose (p a b c : Poly) (u v w : ℝ) :
    eval (compose p a b c) u v w = eval p (eval a u v w) (eval b u v w) (eval c u v w) := by
  induction p <;> simp_all [compose, eval, evalTerm, mul_assoc]

def sumList (p : List Poly) := p.foldr add []
theorem eval_sumList (p : List Poly) (u v w : ℝ) :
    eval (sumList p) u v w = (p.map (fun q => eval q u v w)).sum := by
  induction p <;> simp_all [sumList, eval]

def sumFin {n : ℕ} (p : Fin n → Poly) := sumList (List.ofFn p)
@[simp] theorem eval_sumFin {n : ℕ} (p : Fin n → Poly) (u v w : ℝ) :
    eval (sumFin p) u v w = ∑ i, eval (p i) u v w := by
  simp [sumFin, eval_sumList, List.map_ofFn, Fin.sum_ofFn]

/-- Normalize the signed difference to check exact polynomial identity. -/
def check (p q : Poly) : Bool := (add (sub p q) []).isEmpty
theorem check_sound {p q : Poly} (ok : check p q = true) (u v w : ℝ) :
    eval p u v w = eval q u v w := by
  have he : add (sub p q) [] = [] := List.isEmpty_iff.mp ok
  have hv := congrArg (fun r => eval r u v w) he
  simpa [eval, sub_eq_zero] using hv

end Subharmonic.CWPolynomial
