import RieszProof.MatchingCertPayment
import RieszProof.MatchingCertOrdered
import RieszProof.MiddleFixedTotals
import Certificates.CellEP2P2P2P2P2.Bound

namespace Riesz10S3.MatchingCert
open Finset S3N10 S3N10.CellP N10Cert.EP2P2P2P2P2 Formula CAP.ThreePoint HarmonicRetained
noncomputable section

def sortedTriples : Finset Triple := univ.filter fun t => t.1<t.2.1 ∧ t.2.1<t.2.2

theorem sorted_sum (f : Triple → ℝ) : ∑ t ∈ sortedTriples, f t =
    ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, f (i,j,k) := by
  have hI (i : Fin 10) : Ioi i = univ.filter (i<·) := by ext; simp
  simp only [sortedTriples,sum_filter,Fintype.sum_prod_type,hI]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i<j <;> simp [h]

private theorem pattern_roles : ∀ t ∈ markedTriples,
    let r := firstRoot t
    let b := secondRoot t
    let o := outsider t
    let i := t.1
    let j := t.2.1
    let k := t.2.2
    ((r=i ∧ b=j ∧ o=k) ∨ (r=i ∧ b=k ∧ o=j) ∨ (r=j ∧ b=k ∧ o=i)) ∧
    lab.ptc r b o=0 ∧ lab.cl r=0 ∧ lab.cl b=0 ∧ lab.cl o=0 ∧
    lab.tyc o r=1 ∧ lab.tyc o b=1 ∧
    lab.sdc r b o=0 ∧ lab.sdc r o b=1 ∧ lab.sdc b o r=1 := by decide +kernel

def labeledSlack (X : Fin 10 → E4) (t : Triple) := triangleSlack cert lab X t.1 t.2.1 t.2.2

theorem marked_slack (X : Fin 10 → E4) (t : Triple) (ht : t ∈ markedTriples) :
    let x := dotsOf (dotEdge X) t
    labeledSlack X t = lam cert (cert.pat 0) (x 0) (x 1) (x 2) - ((cert.pat 0).cst:ℝ)/2^40 := by
  intro xs
  obtain ⟨role,tag,cr,cb,co,tor,tob,s₀,s₁,s₂⟩ := pattern_roles t ht
  obtain ⟨_,_,rb,ro,bo,trb,tbr,tro,tbo,_,_,_⟩ := marked_roles t ht
  obtain ⟨h₀,h₁,h₂⟩ := marked_dots X t ht
  have hd : Distinct3 t.1 t.2.1 t.2.2 := by
    obtain ⟨a,b,_⟩ := (mem_filter.mp ht).2
    exact ⟨a.ne,(a.trans b).ne,b.ne⟩
  have orient : labeledSlack X t = triangleSlack cert lab X (firstRoot t) (secondRoot t) (outsider t) := by
    obtain ⟨h12,h23⟩ := triangleSlack_symmetry cert lab lab_ok X
    rcases role with ⟨r,b,o⟩ | ⟨r,b,o⟩ | ⟨r,b,o⟩
    · rw [r,b,o]; rfl
    · rw [r,b,o]; exact (h23 _ _ _ hd).symm
    · rw [r,b,o]
      exact ((h23 _ _ _ ((distinct3_swap12 _ _ _).2 hd)).trans (h12 _ _ _ hd)).symm
  rw [orient]
  change _ = lam cert (cert.pat 0) ((dotsOf (dotEdge X) t) 0) ((dotsOf (dotEdge X) t) 1) ((dotsOf (dotEdge X) t) 2) - _
  rw [h₀,h₁,h₂]
  simp only [triangleSlack,tripleValue,edgeShare,rootedForm,tag,cr,cb,co,trb,tbr,tro,tbo,tor,tob,s₀,s₁,s₂,
    if_neg (not_or.mpr ⟨rb.symm,ro.symm⟩),if_neg (not_or.mpr ⟨rb,bo.symm⟩),
    if_neg (not_or.mpr ⟨ro,bo⟩)]
  change _ = psi cert 0 0 _ + psi cert 1 1 _ + psi cert 1 1 _ -
    2*(sform cert 0 0 1 _ _ _ + sform cert 0 0 1 _ _ _ + sform cert 0 1 1 _ _ _) - _
  unfold dotProduct
  rw [real_inner_comm (X (secondRoot t)) (X (firstRoot t)),
    real_inner_comm (X (outsider t)) (X (firstRoot t)),real_inner_comm (X (outsider t)) (X (secondRoot t))]

private theorem exact_margin : tripZ cert lab = 148437056051280 := by decide +kernel

theorem harmonic_pays_bases {X : Cloud} (hX : IsConfiguration X)
    (bounds : ∀ i j : Fin 10, i≠j → InIv cert (lab.tyc i j) (inner ℝ (X i) (X j)))
    (limits : ∀ t ∈ markedTriples,
      ((dotsOf (dotEdge X) t) 0 < 1) ∧ ((dotsOf (dotEdge X) t) 1 < 1) ∧
      ((dotsOf (dotEdge X) t) 2 < 1)) :
    ∑ t ∈ markedTriples, allocatedBase (dotEdge X) t ≤ (eta:ℝ)*Moments.harmonicGap X := by
  have retained := cell_identity cert lab cert_ok lab_ok X hX.1
  have nonneg := (cell_terms_nonnegative cert lab cert_ok lab_ok slack_all X hX.1 bounds).2
  have mask : ∑ t ∈ markedTriples, labeledSlack X t ≤ ∑ t ∈ sortedTriples, labeledSlack X t := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht; obtain ⟨a,b,_⟩ := (mem_filter.mp ht).2; exact mem_filter.mpr ⟨mem_univ _,a,b⟩
    · intro t ht _
      obtain ⟨a,b⟩ := (mem_filter.mp ht).2
      exact nonneg _ _ _ ⟨a.ne,(a.trans b).ne,b.ne⟩
  have ordered := sum_triangleSlack cert lab lab_ok X
  change CAP.Wsos.dsum3 (triangleSlack cert lab X) = 6 * ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, labeledSlack X (i,j,k) at ordered
  rw [← sorted_sum (labeledSlack X)] at ordered
  have eleft : (∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i<j),
      (pot (inner ℝ (X i) (X j)) - penR cert (lab.tyc i j) (inner ℝ (X i) (X j)))) = energyE X := by
    rw [energyE_eq_pot X hX.1]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ - ((0:Nat):ℝ)/_ = _
    simp
  rw [eleft, ordered, exact_margin] at retained
  have gap : energyE X = Moments.harmonicGap X +45/2 := by linarith only [Middle.energyE_gap X]
  rw [gap] at retained
  have mb : (margin:ℝ) + (∑ t ∈ markedTriples, labeledSlack X t) +
       sum3 (rootedForm cert lab X) ≤ Moments.harmonicGap X := by norm_num [margin]; linarith only [mask,retained]
  have base : ∀ t ∈ markedTriples, allocatedBase (dotEdge X) t =
      ((eta*margin/40:ℚ):ℝ) + (eta:ℝ)*labeledSlack X t + markedAdjustment.value (dotsOf (dotEdge X) t) := by
    intro t ht
    obtain ⟨a,b,c⟩ := limits t ht
    rw [base_as_original_slack _ _ a b c,marked_slack X t ht]
  rw [sum_congr rfl base, sum_add_distrib, sum_add_distrib, sum_const, marked_card,nsmul_eq_mul,
    ← mul_sum]
  have paid := adjustment_paid X hX.1
  have hh := mul_le_mul_of_nonneg_left mb (by norm_num [eta] : 0 ≤ (eta:ℝ))
  push_cast
  linarith only [paid,hh]

end
end Riesz10S3.MatchingCert
