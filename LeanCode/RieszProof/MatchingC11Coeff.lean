import RieszProof.MatchingC11Link

/-! Streamable coefficient checks: the changed C11 target differs from the
original packed power array only in its low-degree Gram and denominator terms. -/

namespace Riesz10S3.C11
open Riesz10S3.MatchingCert CAP.Bernstein S3N10 Formula Finset
noncomputable section

def plane (p : Coefficients) (k : Nat) := p[k]?.getD [[0]]
def row (p : Coefficients) (k j : Nat) := (plane p k)[j]?.getD [0]
def entry (p : Coefficients) (k j i : Nat) := (row p k j)[i]?.getD 0
def fitsCube (p : Coefficients) (n : Nat) : Prop :=
  p.length ≤ n ∧ (∀ k : Fin n, (plane p k).length ≤ n) ∧
    ∀ k j : Fin n, (row p k j).length ≤ n

instance (p : Coefficients) (n : Nat) : Decidable (fitsCube p n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem rational_realizes : Realizes ratArithmetic (fun q : ℚ => (q : ℝ)) where
  rat _ := rfl
  add _ _ := Rat.cast_add _ _
  neg _ := Rat.cast_neg _
  mul _ _ := Rat.cast_mul _ _

theorem entries_eval (p : Coefficients) (n : Nat) (h : fitsCube p n) (x y z : ℝ) :
    eval3 x y z p = ∑ k ∈ range n, ∑ j ∈ range n, ∑ i ∈ range n,
      (entry p k j i : ℝ)*x^i*y^j*z^k := by
  obtain ⟨hk,hj,hi⟩ := h
  rw [eval3, horner_sum _ _ ((rational_realizes.lift x).lift y) z n p hk]
  refine sum_congr rfl fun k hk' => ?_
  change horner y _ (plane p k)*z^k = _
  rw [horner_sum _ _ (rational_realizes.lift x) y n (plane p k) (hj ⟨k,mem_range.mp hk'⟩),sum_mul]
  refine sum_congr rfl fun j hj' => ?_
  change horner x _ (row p k j)*y^j*z^k = _
  rw [horner_sum _ _ rational_realizes x n (row p k j)
    (hi ⟨k,mem_range.mp hk'⟩ ⟨j,mem_range.mp hj'⟩),sum_mul,sum_mul]
  rfl

def slotAt (P : Params) (packed k j i : Nat) :=
  coef P packed (i+(P.n+1)*(j+(P.n+1)*k))

def ties (P : Params) (h : Nat) (Q : Params) (orig gain : Nat) (corr : Coefficients) (k : Nat) : Prop :=
  ∀ j i : Fin (P.n+1), (slotAt P h k j i : ℚ) =
    gain * (slotAt Q orig k j i : ℚ) - entry corr k j i

instance (P : Params) (h : Nat) (Q : Params) (orig gain : Nat) (corr : Coefficients) (k : Nat) :
    Decidable (ties P h Q orig gain corr k) := by unfold ties; infer_instance

theorem transfer_coeffs (P : Params) (h : Nat) (Q : Params) (orig gain : Nat) (corr : Formula)
    (hn : Q.n = P.n) (shape : fitsCube (compileFormula corr) (P.n+1))
    (checked : ∀ k : Fin (P.n+1), ties P h Q orig gain (compileFormula corr) k) (x y z : ℝ) :
    pEval P h x y z = gain * pEval Q orig x y z - corr.value ![x,y,z] := by
  rw [← compiled_value ![x,y,z] corr]
  change _ = _ - eval3 x y z (compileFormula corr)
  rw [entries_eval _ _ shape]
  simp only [pEval, ← sub_eq_add_neg, hn, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have e := checked ⟨k,mem_range.mp hk⟩ ⟨j,mem_range.mp hj⟩ ⟨i,mem_range.mp hi⟩
  have ec := congrArg (fun q : ℚ => (q:ℝ)) e
  simp only [Rat.cast_intCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, slotAt, hn] at ec
  rw [ec]
  ring

def correction (C : Cert) (p : Pat) (byGram : Bool) :=
   lit (2*C.c2*840*C.c3 : Nat) * denominatorPoly C p * (if byGram then gramPoly C p else 1)

theorem target_tied (C : Cert) (Q : PatP) (p : Pat) (P : Params) (h den : Nat)
    (byGram : Bool) (orig : Nat) (ho : orig = oldData C Q p) (hn : Q.n = P.n)
    (shape : fitsCube (compileFormula (correction C p byGram)) (P.n+1))
    (checks : ∀ k : Fin (P.n+1), ties P h Q.pH orig (den*caseFactor C byGram*2^Q.r)
      (compileFormula (correction C p byGram)) k) (x y z : ℝ) :
    pEval P h x y z = (targetExpr C Q p den byGram).value ![x,y,z] := by
  have hval := transfer_coeffs P h Q.pH orig _ _ hn shape checks x y z
  rw [ho] at hval
  change _ = ((((den*caseFactor C byGram*2^Q.r : Nat) : ℚ) : ℝ)) *
    (packedExpr Q.pH (oldData C Q p)).value ![x,y,z] - (correction C p byGram).value ![x,y,z]
  rw [packedExpr_real, Rat.cast_natCast]
  exact hval

theorem gram_tied (C : Cert) (p : Pat) (P : Params) (g gain : Nat)
    (shape : fitsCube (compileFormula (lit gain * gramPoly C p)) (P.n+1))
    (checks : ∀ k : Fin (P.n+1), ties P g P g 0 (compileFormula (lit gain * gramPoly C p)) k) (x y z : ℝ) :
    pEval P g x y z = (constraintExpr C p gain).value ![x,y,z] := by
  have hval := transfer_coeffs P g P g 0 _ rfl shape checks x y z
  change _ = -((lit gain * gramPoly C p).value ![x,y,z])
  simpa only [Nat.cast_zero, zero_mul, zero_sub] using hval

end
end Riesz10S3.C11
