import RieszProof.MatchingCertPolynomial
import RieszProof.ScalarCertTransfer

/-! Exact rational polynomials in the two certificate variables. The outer
list increases in the degree of y, and each row increases in the degree of x. -/

namespace Riesz10S3.ScalarBivar
open MatchingCert

abbrev Bi := List (List ℚ)
def arithmetic : Arithmetic Bi := ratArithmetic.lift.lift
def C (q : ℚ) : Bi := [[q]]
def Y : Bi := [[0],[1]]
def X : Bi := [[0,1]]
def add (p q : Bi) : Bi := arithmetic.add p q
def neg (p : Bi) : Bi := arithmetic.neg p
def sub (p q : Bi) : Bi := add p (neg q)
def mul (p q : Bi) : Bi := arithmetic.mul p q
def scale (c : ℚ) (p : Bi) : Bi := mul (C c) p
def pow (p : Bi) : ℕ → Bi
  | 0 => C 1
  | j+1 => mul (pow p j) p
noncomputable def eval (p : Bi) (y x : ℝ) : ℝ := horner y (horner x (fun q : ℚ => (q : ℝ))) p

private theorem qsound : Realizes ratArithmetic (fun q : ℚ => (q : ℝ)) where
  rat _ := rfl
  add _ _ := Rat.cast_add _ _
  neg _ := Rat.cast_neg _
  mul _ _ := Rat.cast_mul _ _

theorem eval_add (p q : Bi) (y x : ℝ) : eval (add p q) y x = eval p y x + eval q y x :=
  ((qsound.lift x).lift y).add _ _
theorem eval_neg (p : Bi) (y x : ℝ) : eval (neg p) y x = -eval p y x :=
  ((qsound.lift x).lift y).neg _
theorem eval_sub (p q : Bi) (y x : ℝ) : eval (sub p q) y x = eval p y x - eval q y x := by
  simp only [sub, eval_add, eval_neg, sub_eq_add_neg]
theorem eval_mul (p q : Bi) (y x : ℝ) : eval (mul p q) y x = eval p y x * eval q y x :=
  ((qsound.lift x).lift y).mul _ _
theorem eval_C (q : ℚ) (y x : ℝ) : eval (C q) y x = q := by simp [eval, C, horner]
theorem eval_X (y x : ℝ) : eval X y x = x := by simp [eval, X, horner]
theorem eval_Y (y x : ℝ) : eval Y y x = y := by simp [eval, Y, horner]
theorem eval_scale (q : ℚ) (p : Bi) (y x : ℝ) : eval (scale q p) y x = q * eval p y x := by
  simp only [scale, eval_mul, eval_C]
theorem eval_pow (p : Bi) (y x : ℝ) : ∀ n, eval (pow p n) y x = (eval p y x)^n
  | 0 => by simp only [pow, eval_C, Rat.cast_one, pow_zero]
  | n+1 => by simp only [pow, eval_mul, eval_pow p y x n, pow_succ]

def expPoly (n : ℕ) (L : ℚ) : Bi :=
  ((List.range n).map fun i => [L ^ i / (i.factorial : ℚ)])
def expTwo : Bi := scale 2 (expPoly 16 0.693147180559)
def expFive : Bi := expPoly 6 (-0.18232156)
def D : Bi := add (add Y (C 5)) (mul (sub (scale 2 Y) (C 2)) expTwo)
def U : Bi := add (add Y (C 4)) (mul (sub Y (C 2)) expTwo)
def lam : Bi := scale (1/12905.859375) U
def d : Bi := sub (scale 0.3 (sub D (add (C 1) Y))) (scale (0.6*19303.7890625) lam)
def hminus : Bi := sub (sub (scale (10/3) (sub D (scale 38642.578125 lam))) (scale 12 d))
  (C (63/100000000))

/-- Coefficient of degree i in (1-T)^(-2) (1-7T/2)^(-2). -/
def fourCoeff (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (i+1), ((i-j+1 : ℕ) : ℚ) * (j+1) * (7/2 : ℚ)^j

/-- Complete homogeneous polynomial in 1,1,7/2,7/2,x of degree i. -/
def hom (i : ℕ) : Bi := [(List.range (i+1)).map fun j => fourCoeff (i-j)]

/-- (y)_k / (6^k k!), using the rising product recurrence. -/
def weight : ℕ → Bi
  | 0 => C 1
  | k+1 => scale (1 / (6 * (k+1 : ℚ))) (mul (weight k) (add Y (C k)))

def prefixPoly : ℕ → Bi
  | 0 => C 0
  | n+1 => add (prefixPoly n) (mul (weight (n+4)) (hom n))

def Klo (degree : ℕ) : Bi := scale 5 (mul expFive (prefixPoly (degree-3)))
def B : Bi := sub (sub (add (add (C 383.4375) (scale 52.5 X)) (scale (1/4) (pow X 2)))
  (scale 3 (pow X 3))) (pow X 4)
def Rlo (degree : ℕ) : Bi :=
  sub (sub (mul (sub (C 41) (scale 6 X))
    (sub (sub (Klo degree) (mul lam B)) (C (1/400000000)))) (scale (1/6) d)) (C (1/200000000))

end Riesz10S3.ScalarBivar
