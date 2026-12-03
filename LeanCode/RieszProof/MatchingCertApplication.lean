import RieszProof.MatchingCertResidual
import RieszProof.MatchingCertIncidence

/-! Evaluate the certified Section 8 inequality on all forty actual marked
triples. Each single-edge price then occurs exactly once in the total. -/

namespace Riesz10S3.MatchingCert
open N10Cert.EP2P2P2P2P2 (lab)
open Finset
noncomputable section

private theorem eval_power (xs : Fin 3 → ℝ) (t : Formula) :
    ∀ k, (t.power k).value xs = (t.value xs)^k
  | 0 => by norm_num [Formula.power, Formula.value, OfNat.ofNat]
  | k+1 => by change t.value xs * (t.power k).value xs = _; rw [eval_power xs t k, pow_succ']

private theorem eval_add (xs : Fin 3 → ℝ) (a b : Formula) :
    (a + b).value xs = a.value xs + b.value xs := rfl
private theorem eval_sub (xs : Fin 3 → ℝ) (a b : Formula) :
    (a - b).value xs = a.value xs - b.value xs := rfl
private theorem eval_mul (xs : Fin 3 → ℝ) (a b : Formula) :
    (a * b).value xs = a.value xs * b.value xs := rfl
private theorem eval_lit (xs : Fin 3 → ℝ) (q : ℚ) : (Formula.lit q).value xs = q := rfl
private theorem eval_nat (xs : Fin 3 → ℝ) (n : ℕ) : (OfNat.ofNat n : Formula).value xs = n :=
  Rat.cast_natCast _

/-- The Section 8 price q depends only on the dot product of that edge. -/
def price (s : ℝ) : ℝ := edgeQ ![s,0,0] (.var 0)

theorem edgeQ_eq (x : Fin 3 → ℝ) (t : Formula) : edgeQ x t = price (t.value x) := by
  simp only [price, edgeQ, Formula.potential, eval_add, eval_mul, eval_sub, eval_lit,
    eval_power, eval_nat x 3, eval_nat x 2, eval_nat ![t.value x,0,0] 3,
    eval_nat ![t.value x,0,0] 2]
  rfl

/-- First the marked edge, then the two ordinary edges of the triangle. -/
def edgesOf (t : Triple) : Edge × Edge × Edge :=
  let ab := (t.1,t.2.1)
  let ac := (t.1,t.2.2)
  let bc := t.2
  if lab.tyc ab.1 ab.2 = 0 then (ab,ac,bc)
  else if lab.tyc ac.1 ac.2 = 0 then (ac,ab,bc) else (bc,ab,ac)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_three : ∀ t : Triple, t ∈ markedTriples →
    let (a,b,c) := edgesOf t
    (orderedEdges.filter (fun e => incident t e)) = {a,b,c} ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ multiplicity a = 8 ∧ multiplicity b = 2 ∧ multiplicity c = 2 := by
  decide +kernel

def dotsOf (dot : Edge → ℝ) (t : Triple) : Fin 3 → ℝ :=
  ![dot (edgesOf t).1, dot (edgesOf t).2.1, dot (edgesOf t).2.2]

/-- The term made of the original slack, the original margin, and the
linear lower bound on the square, before including the three q prices. -/
def allocatedBase (dot : Edge → ℝ) (t : Triple) : ℝ :=
  let x := dotsOf dot t
  (Formula.common (.var 0) (.var 1) (.var 2)).value x + Formula.eta / (16*(1-x 0))

theorem residual_as_allocation (dot : Edge → ℝ) (t : Triple) (ht : t ∈ markedTriples) :
    residual ((dotsOf dot t) 0) ((dotsOf dot t) 1) ((dotsOf dot t) 2) =
    allocatedBase dot t + ∑ e ∈ orderedEdges.filter (fun e => incident t e),
      price (dot e) / multiplicity e := by
  have h := actual_three t ht
  generalize htr : edgesOf t = abc at *
  obtain ⟨a,b,c⟩ := abc
  obtain ⟨hset,ab,ac,bc,ma,mb,mc⟩ := h
  rw [hset, sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton, ma, mb, mc]
  simp only [residual, allocatedBase, dotsOf, htr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, edgeQ_eq, Formula.value, Nat.cast_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The numerical matching certificate summed with the exact incidences. -/
theorem forty_residuals (dot : Edge → ℝ)
    (bounds : ∀ t ∈ markedTriples,
      (dotsOf dot t 0 ∈ Set.Icc (-86/100 : ℝ) (-78/100)) ∧
      (dotsOf dot t 1 ∈ Set.Icc (-78/100 : ℝ) (485/1000)) ∧
      (dotsOf dot t 2 ∈ Set.Icc (-78/100 : ℝ) (485/1000))) :
    0 < (∑ t ∈ markedTriples, allocatedBase dot t) + ∑ e ∈ orderedEdges, price (dot e) := by
  refine strict_total _ _ fun t ht => ?_
  rw [← residual_as_allocation dot t ht]
  obtain ⟨hz,hu,hv⟩ := bounds t ht
  exact residual_pos _ _ _ hz hu hv

end
end Riesz10S3.MatchingCert
