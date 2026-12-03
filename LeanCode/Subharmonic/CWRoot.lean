import Subharmonic.CWThreePoint
import Subharmonic.CWPolynomial

/-! Composition of the separately certified rooted Gram blocks. -/
noncomputable section
namespace Subharmonic.CWThreePoint
open Finset

theorem RootPSD.add {F G : Price} (hF : RootPSD F) (hG : RootPSD G) :
    RootPSD (fun u v w => F u v w + G u v w) := by
  intro X hx r
  have eqn (i j : Label) : (if r ≠ i ∧ r ≠ j then
      F (dot X r i) (dot X r j) (dot X i j) + G (dot X r i) (dot X r j) (dot X i j) else 0) =
      (if r ≠ i ∧ r ≠ j then F (dot X r i) (dot X r j) (dot X i j) else 0) +
      (if r ≠ i ∧ r ≠ j then G (dot X r i) (dot X r j) (dot X i j) else 0) := by
    split_ifs <;> simp
  simp only [eqn, sum_add_distrib]
  exact add_nonneg (hF X hx r) (hG X hx r)

namespace RootPolynomial
open CWPolynomial

/-- The polynomial recurrence in the CAP Legendre kernel. -/
def kernelPair : ℕ → Poly × Poly
  | 0 => (const 0, const 1)
  | k+1 =>
    let x := sub Z (mul X Y)
    let d := mul (sub (const 1) (pow X 2)) (sub (const 1) (pow Y 2))
    let (prev,curr) := kernelPair k
    (curr, sub (scale (2*k+1 : ℕ) (mul x curr)) (scale (k*k : ℕ) (mul d prev)))

theorem eval_kernelPair (k : ℕ) (u v w : ℝ) :
    (eval (kernelPair k).1 u v w, eval (kernelPair k).2 u v w) =
      CAP.Wsos.qPair (w-u*v) ((1-u^2)*(1-v^2)) k := by
  induction k with
  | zero => simp [kernelPair, CAP.Wsos.qPair]
  | succ k ih =>
    rw [CAP.Wsos.qPair, ← ih]
    simp only [kernelPair, eval_sub, eval_scale, eval_mul, eval_pow, eval_const, eval_X, eval_Y, eval_Z]
    push_cast
    congr 1
    ring

def harmonic (k : ℕ) : Poly := scale (1 / (k.factorial : ℚ)) (kernelPair k).2

@[simp] theorem eval_harmonic (k : ℕ) (u v w : ℝ) : eval (harmonic k) u v w = kernel k u v w := by
  simp only [harmonic, eval_scale, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    kernel, CAP.Wsos.qV, ← congrArg Prod.snd (eval_kernelPair k u v w)]
  ring

def blockPoly {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → Poly) : Poly :=
  mul (harmonic k) (sumFin fun i => sumFin fun j =>
    scale (A i j) (mul (compose (p i) X (const 0) (const 0))
                       (compose (p j) Y (const 0) (const 0))))

theorem eval_blockPoly {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → Poly)
    (u v w : ℝ) : eval (blockPoly k A p) u v w =
      block k (A.map (Rat.cast : ℚ → ℝ)) (fun i t => eval (p i) t 0 0) u v w := by
  simp only [blockPoly, block, eval_mul, eval_harmonic, eval_sumFin, eval_scale, eval_compose,
    eval_X, eval_Y, eval_const, Rat.cast_zero, Matrix.map_apply, mul_assoc]

end RootPolynomial
open CWPolynomial

/-- Orbit sum of the six ordered triples, including the diagonal correction. -/
def cyclicPoly (p : Poly) : Poly :=
  add (add (add (add (add p (compose p Y X Z)) (compose p Y Z X))
    (compose p Z Y X)) (compose p Z X Y))
    (add (compose p X Z Y) (scale (1/4)
      (add (add (compose p X X (const 1)) (compose p Y Y (const 1))) (compose p Z Z (const 1)))))

theorem eval_cyclicPoly (p : Poly) (u v w : ℝ) :
    eval (cyclicPoly p) u v w = cyclic (eval p) u v w := by
  simp only [cyclicPoly, cyclic, eval_add, eval_scale, eval_compose, eval_X, eval_Y, eval_Z, eval_const]
  push_cast
  ring

end Subharmonic.CWThreePoint
