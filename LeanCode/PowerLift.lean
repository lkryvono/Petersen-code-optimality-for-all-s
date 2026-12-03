import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Petersen.PowerLift

private noncomputable def gap {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  s.sum (fun i => f (z i)) - 15 * f c - 30 * f 1

private theorem shiftGap {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (a c : ℝ) (f g h : ℝ → ℝ) (hid : ∀ x, f x = a * g x + h x) :
    gap s z c f = a * gap s z c g + gap s z c h := by
  simp only [gap, hid, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def node (c : ℝ) (j : Nat) : ℝ := if j < 2 then c else 1

noncomputable def basis (c : ℝ) : Nat → ℝ → ℝ
  | 0, x => x^7
  | j+1, x => (x-node c j)*basis c j x

noncomputable def momentGap {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (c : ℝ) (j n : Nat) : ℝ :=
  gap s z c (fun x => x^n * basis c j x)

private theorem step {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (c : ℝ) (j n : Nat) :
    momentGap s z c j (n+1) = node c j * momentGap s z c j n +
      momentGap s z c (j+1) n :=
  shiftGap s z (node c j) c _ _ _ (fun x =>
    show x^(n+1)*basis c j x =
      node c j*(x^n*basis c j x)+x^n*((x-node c j)*basis c j x) from by ring)

private theorem basisFour (c x : ℝ) :
    basis c 4 x = (x-1)^2*(x-c)^2*x^7 :=
  show (x-1)*((x-1)*((x-c)*((x-c)*x^7))) = _ from by ring

private theorem fourth {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (c : ℝ) (n : Nat) :
    0 ≤ momentGap s z c 4 n := by
  simpa [momentGap, gap, basisFour] using
    (Finset.sum_nonneg (s:=s) (f:=fun i => (z i)^n *
      (((z i)-1)^2*((z i)-c)^2*(z i)^7))
      (fun i hi => mul_nonneg (pow_nonneg (hz i hi) n)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (hz i hi) 7))))

/-- Extension of the four inequalities at exponent zero to every additional power.
The two reference nodes have multiplicities fifteen and thirty. -/
theorem fourToAll {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (c : ℝ) (hc : 0 ≤ c)
    (seeds : ∀ j, j < 4 → 0 ≤ momentGap s z c j 0) :
    ∀ n j, j < 4 → 0 ≤ momentGap s z c j n :=
  Nat.rec seeds (fun n ih j hj =>
    have ha : 0 ≤ node c j :=
      if h : j < 2 then by simpa only [node, if_pos h] using hc
      else by simpa only [node, if_neg h] using (zero_le_one : (0:ℝ) ≤ 1)
    have hb : 0 ≤ momentGap s z c (j+1) n :=
      if h : j+1 < 4 then ih (j+1) h
      else have he : j+1 = 4 := by omega
           he.symm ▸ fourth s z hz c n
    (add_nonneg (mul_nonneg ha (ih j hj)) hb).trans_eq (step s z c j n).symm)

#print axioms fourToAll

end Petersen.PowerLift
