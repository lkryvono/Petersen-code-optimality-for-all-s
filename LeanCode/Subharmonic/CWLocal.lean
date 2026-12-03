import Subharmonic.CWSlack
import Subharmonic.CWPolynomial

/-! A sparse polynomial for an unrooted weighted Gram matrix. -/
namespace Subharmonic.CWLocal
open CWPolynomial CWThreePoint

def gramPoly : Poly :=
  sub (sub (sub (add (const 1) (scale 2 (mul (mul X Y) Z))) (pow X 2)) (pow Y 2)) (pow Z 2)

def weightPoly : Weight → Poly
  | .sos => const 1
  | .gram => gramPoly
  | .disk => sub (const 1) (pow X 2)
  | .left => add (const 1) X
  | .right => sub (const 1) X
  | .gramdisk => mul gramPoly (sub (const 1) (pow X 2))

theorem eval_weight (g : Weight) (u v t : ℝ) :
    eval (weightPoly g) u v t = g.eval u v t := by
  cases g <;> simp only [weightPoly, gramPoly, Weight.eval, eval_const, eval_add, eval_sub,
    eval_scale, eval_mul, eval_pow, eval_X, eval_Y, eval_Z, Rat.cast_one, Rat.cast_ofNat] <;> ring

def blockPoly {n : ℕ} (w : Weight) (A : Matrix (Fin n) (Fin n) ℚ) (basis : List Poly) : Poly :=
  mul (weightPoly w) (sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
    scale (A i j) (mul (basis.getD i.val []) (basis.getD j.val [])))))

theorem blockPoly_nonneg {n : ℕ} (w : Weight) (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosSemidef) (basis : List Poly) {u v t : ℝ}
    (h : Physical u v t) : 0 ≤ eval (blockPoly w A basis) u v t := by
  simpa [blockPoly, eval_weight, localBlock, mul_assoc] using
    localBlock_nonneg w hA (fun i a b c => eval (basis.getD i.val []) a b c) h

end Subharmonic.CWLocal
