import RieszProof.MatchingCertRootSum
import RieszProof.MatchingCertExpanded
namespace Riesz10S3.MatchingCert
open Finset S3N10 CAP.ThreePoint N10Cert.EP2P2P2P2P2 Formula
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem marked_roles : ∀ t ∈ markedTriples,
    let r := firstRoot t
    let b := secondRoot t
    let o := outsider t
    partner r = b ∧ partner b = r ∧ r ≠ b ∧ r ≠ o ∧ b ≠ o ∧
    lab.tyc r b = 0 ∧ lab.tyc b r = 0 ∧ lab.tyc r o = 1 ∧ lab.tyc b o = 1 ∧
    ((edgesOf t).2.1 = (r,o) ∨ (edgesOf t).2.1 = (o,r)) ∧
    ((edgesOf t).2.2 = (b,o) ∨ (edgesOf t).2.2 = (o,b)) ∧
    ordChk lab (cert.pat 0) r b o = true := by decide +kernel

theorem marked_dots (X : Fin 10 → E4) (t : Triple) (ht : t ∈ markedTriples) :
    let x := dotsOf (dotEdge X) t
    x 0 = dotProduct X (firstRoot t) (secondRoot t) ∧
    x 1 = dotProduct X (firstRoot t) (outsider t) ∧
    x 2 = dotProduct X (secondRoot t) (outsider t) := by
  have h := marked_roles t ht
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁,h₂,_⟩ := h
  have edge (e : Edge) (a b : Fin 10) (he : e=(a,b) ∨ e=(b,a)) : dotEdge X e = dotProduct X a b := by
    rcases he with rfl | rfl
    · rfl
    · exact dot_comm X b a
  exact ⟨rfl,edge _ _ _ h₁,edge _ _ _ h₂⟩

def line (k i : ℕ) : ℝ := (((((lines[k]?.getD [])[i]?.getD 0 : ℤ):ℚ)/10^8 : ℚ):ℝ)

def adjTerm (X : Fin 10 → E4) (t : Triple) (k i : ℕ) : ℝ :=
  let xs := dotsOf (dotEdge X) t
  let z := xs 0
  let u := xs 1
  let v := xs 2
  let a := line k i
  let Z := (1-z^2)^k
  a*(Z * columnAt k i 0 z / 4 + legendre z u v k * columnAt k i 1 u +
      legendre z v u k * columnAt k i 1 v) - a^2/(16*(eta:ℝ))*Z

private theorem val_mul (x : Fin 3 → ℝ) (a b : Formula) : (a*b).value x = a.value x*b.value x := rfl
private theorem val_sub (x : Fin 3 → ℝ) (a b : Formula) : (a-b).value x = a.value x-b.value x := rfl
private theorem val_add (x : Fin 3 → ℝ) (a b : Formula) : (a+b).value x = a.value x+b.value x := rfl
private theorem val_lit (x : Fin 3 → ℝ) (q : ℚ) : (lit q).value x = q := rfl
private theorem val_one (x : Fin 3 → ℝ) : (1:Formula).value x = 1 := by change ((1:ℚ):ℝ)=1; norm_num
private theorem val_var (x : Fin 3 → ℝ) (i : Fin 3) : (var i).value x = x i := rfl
private theorem val_pow (x : Fin 3 → ℝ) (p : Formula) : ∀ k, (power p k).value x = p.value x ^ k
  | 0 => by rw [power,val_one,pow_zero]
  | k+1 => by rw [power,val_mul,val_pow x p k,pow_succ']

theorem markedAdjustment_expanded (X : Fin 10 → E4) (t : Triple) :
    markedAdjustment.value (dotsOf (dotEdge X) t) = ∑ k ∈ range 7, ∑ i ∈ range 4, adjTerm X t k i := by
  rw [markedAdjustment,allColumns,rangeSum_value]
  refine sum_congr rfl fun k _ => ?_
  rw [rangeSum_value]
  refine sum_congr rfl fun i _ => ?_
  simp only [val_sub,val_add,val_mul,val_lit,val_var,val_one,val_pow,formula_kernel_eq,
    value_column,adjTerm,line, Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_intCast,pow_two]
  ring

theorem legendre_swap (a b c : ℝ) (k : ℕ) : legendre a b c k = legendre b a c k := by
  simp only [legendre,mul_comm]

def kernelCross (X : Fin 10 → E4) (k i : Nat) (r j : Fin 10) :=
  line k i * (coefficientAt X k i r j * rootKernel X r k j (partner r))

def kernelCost (X : Fin 10 → E4) (k i : Nat) (r : Fin 10) :=
  let Z := (1-dotProduct X r (partner r)^2)^k
  line k i * (coefficientAt X k i r (partner r)*Z) - (line k i)^2/(4*(eta:ℝ))*Z

theorem adjTerm_allocated (X : Fin 10 → E4) (t : Triple) (ht : t ∈ markedTriples) (k i : Nat) :
    adjTerm X t k i =
      (kernelCross X k i (firstRoot t) (outsider t) + kernelCross X k i (secondRoot t) (outsider t)) +
      (kernelCost X k i (firstRoot t)/8 + kernelCost X k i (secondRoot t)/8) := by
  let r := firstRoot t
  let b := secondRoot t
  let o := outsider t
  obtain ⟨pr,pb,rb,ro,bo,t₁,t₂,t₃,t₄,_,_,_⟩ := marked_roles t ht
  obtain ⟨hz,hu,hv⟩ := marked_dots X t ht
  simp only [adjTerm,hz,hu,hv,kernelCross,kernelCost,pr,pb,coefficientAt,if_neg rb,if_neg rb.symm,
    if_neg ro,if_neg bo,t₁,t₂,t₃,t₄]
  change _ = ((_ * (_ * legendre (dotProduct X r o) (dotProduct X r b) (dotProduct X o b) k) +
    _ * (_ * legendre (dotProduct X b o) (dotProduct X b r) (dotProduct X o r) k)) + _)
  rw [dot_comm X o b,dot_comm X b r,dot_comm X o r,legendre_swap (dotProduct X r o) (dotProduct X r b),
    legendre_swap (dotProduct X b o) (dotProduct X r b)]
  dsimp only [r,b,o] at *
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem adjustment_paid (X : Fin 10 → E4) (hX : ∀ r, ‖X r‖ = 1) :
    (∑ t ∈ markedTriples, markedAdjustment.value (dotsOf (dotEdge X) t)) ≤
      (eta:ℝ)*sum3 (HarmonicRetained.rootedForm cert lab X) := by
  simp_rw [markedAdjustment_expanded]
  rw [rooted_sum_expanded, mul_sum, sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [mul_sum, sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h := allocated_column_le X hX k (by have := mem_range.mp hk; omega) (eta:ℝ) (line k i)
    (by norm_num [eta]) (coefficientAt X k i) (fun r => by simp [coefficientAt])
  exact (sum_congr rfl fun t ht => adjTerm_allocated X t ht k i).le.trans h

end
end Riesz10S3.MatchingCert
