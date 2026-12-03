import Subharmonic.CWRoot
import Subharmonic.CWThreePointCheck

/-! Checked polynomial identity for the rooted and local parts of the dual. -/
namespace Subharmonic.CWThreePoint
open CWPolynomial

def edgePower (k : ℕ) (x : Poly) : Poly := pow (scale (1/2) (add (const 1) x)) k

/-- Price for one unordered triangle, in the same units as `cyclicPoly`. -/
def targetPoly (k : ℕ) : Poly :=
  scale (1/8) (sub (add (add (edgePower k X) (edgePower k Y)) (edgePower k Z))
    (const (3*Ordinary.refMean k)))

theorem eval_targetPoly (k : ℕ) (u v w : ℝ) : eval (targetPoly k) u v w = target k u v w := by
  simp [targetPoly, edgePower, target, div_eq_inv_mul]

/-- Average a local SOS polynomial over the six orders of the Gram entries. -/
def symPoly (p : Poly) : Poly := scale (1/6) (sumList
  [p, compose p Y X Z, compose p Y Z X, compose p Z Y X, compose p Z X Y, compose p X Z Y])

theorem eval_symPoly (p : Poly) (u v w : ℝ) : eval (symPoly p) u v w = symmetrize (eval p) u v w := by
  simp [symPoly, eval_sumList, symmetrize]
  ring

/-- Bind the exact rational polynomial identity to the checked rooted-PSD
and local nonnegativity witnesses. -/
theorem moment_of_check {k : ℕ} {F S : Poly} (hp : RootPSD (eval F))
    (hs : ∀ u v t, Physical u v t → 0 ≤ eval S u v t)
    (ok : check (targetPoly k) (add (cyclicPoly F) (symPoly S)) = true)
    {X : Cloud} (hu : UnitCloud X) : 0 ≤ delta X (fun z => z^k) :=
  moment_of_identity k (eval F) (eval S) hp hs (fun u v t => by
    simpa only [eval_targetPoly,eval_add,eval_cyclicPoly,eval_symPoly] using check_sound ok u v t) hu

end Subharmonic.CWThreePoint
