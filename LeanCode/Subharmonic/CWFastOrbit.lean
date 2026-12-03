import Subharmonic.CWFast
import Subharmonic.CWThreePointPoly

namespace Subharmonic.CWFast
open CWPolynomial CWThreePoint

private abbrev x : Exponent := (1,0,0)
private abbrev y : Exponent := (0,1,0)
private abbrev z : Exponent := (0,0,1)
private abbrev one : Exponent := (0,0,0)

def orbit (p : Poly) : Poly :=
  p ++ subst p y x z ++ subst p y z x ++ subst p z y x ++ subst p z x y ++ subst p x z y

def diag (p : Poly) : Poly :=
  scale (1/4) (subst p x x one ++ subst p y y one ++ subst p z z one)

def cyclicRaw (p : Poly) : Poly := orbit p ++ diag p
def symRaw (p : Poly) : Poly := scale (1/6) (orbit p)

theorem eval_cyclicRaw (p : Poly) (u v w : ℝ) :
    eval (cyclicRaw p) u v w = eval (cyclicPoly p) u v w := by
  simp [cyclicRaw, orbit, diag, eval_subst, mon, eval_cyclicPoly, cyclic, div_eq_inv_mul]
  ring

theorem eval_symRaw (p : Poly) (u v w : ℝ) :
    eval (symRaw p) u v w = eval (symPoly p) u v w := by
  simp [symRaw, orbit, eval_subst, mon, eval_symPoly, symmetrize, div_eq_inv_mul]
  ring

end Subharmonic.CWFast
