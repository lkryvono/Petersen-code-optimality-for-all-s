import RieszProof.MatchingCertRetained
import Mathlib.Order.Interval.Finset.Fin

namespace Riesz10S3.HarmonicRetained
open Finset CAP.ThreePoint CAP.Wsos S3N10
noncomputable section

/-- The six orderings of every unordered triple have the same value. -/
theorem ordered_eq_six_sorted {n : Nat} (f : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k, Distinct3 i j k → f j i k = f i j k)
    (h23 : ∀ i j k, Distinct3 i j k → f i k j = f i j k) :
    dsum3 f = 6 * ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, f i j k := by
  let F := fun i j k => if Distinct3 i j k then f i j k else 0
  have a12 (i j k) : F j i k = F i j k := by
    by_cases h : Distinct3 i j k <;> simp [F, distinct3_swap12 i j k, h, h12]
  have a23 (i j k) : F i k j = F i j k := by
    by_cases h : Distinct3 i j k <;> simp [F, distinct3_swap23 i j k, h, h23]
  have a231 (i j k) : F j k i = F i j k := (a23 j i k).trans (a12 i j k)
  have a312 (i j k) : F k i j = F i j k := (a12 i k j).trans (a23 i j k)
  have a321 (i j k) : F k j i = F i j k := (a23 k i j).trans (a312 i j k)
  let U := fun i j k => if i<j ∧ j<k then F i j k else 0
  have point (i j k) : F i j k = U i j k + U i k j + U j i k + U j k i + U k i j + U k j i := by
    simp only [U,a12 i j k,a23 i j k,a231 i j k,a312 i j k,a321 i j k]
    by_cases hd : Distinct3 i j k
    · obtain ⟨hij,hik,hjk⟩ := hd
      split_ifs <;> first | exfalso; omega | ring
    · have hz : F i j k = 0 := if_neg hd
      simp [hz]
  have total : dsum3 f = 6 * sum3 U := by
    change sum3 F = _
    rw [sum3_congr point]
    simp only [sum3_add, sum3_swap12 U, sum3_swap23 U, sum3_perm231 U, sum3_perm312 U, sum3_perm321 U]
    ring
  have Ioi_filter (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext j; simp
  rw [total]
  congr 1
  simp only [sum3, Ioi_filter, sum_filter]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij]
    refine sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · have hd : Distinct3 i j k := ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩
      simp [U,F,hij,hjk,hd]
    · simp [U,hij,hjk]
  · simp [U,hij]

theorem triangleSlack_symmetry (C : Cert) (L : Lab) (hL : labOk C L = true) (x : Fin 10 → E4) :
    (∀ i j k, Distinct3 i j k → triangleSlack C L x j i k = triangleSlack C L x i j k) ∧
    (∀ i j k, Distinct3 i j k → triangleSlack C L x i k j = triangleSlack C L x i j k) := by
  have hpair : ∀ i j : Fin 10, i ≠ j → pairChk C L i j = true := labOk_pair C L hL
  have htri : ∀ i j k : Fin 10, i < j → j < k → triChk C L i j k = true := labOk_tri C L hL
  have hpt : ∀ i j k : Fin 10, Distinct3 i j k →
      L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k := by
    refine tri_cases (P := fun i j k => L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k) ?_
    intro a b c hab hbc
    obtain ⟨-, ⟨e1,e2,e3,e4,e5⟩,-⟩ := triChk_eq C L a b c (htri a b c hab hbc)
    exact ⟨⟨e2,e1⟩, ⟨e4.trans e1.symm,e1.symm⟩, ⟨e2.symm,e3.trans e2.symm⟩,
      ⟨e5.trans e3.symm,e2.trans e3.symm⟩, ⟨e1.trans e4.symm,e5.trans e4.symm⟩,
      ⟨e3.trans e5.symm,e4.trans e5.symm⟩⟩
  have root (i j k : Fin 10) : rootedForm C L x i k j = rootedForm C L x i j k := by
    by_cases h : j=i ∨ k=i
    · simp [rootedForm,h,h.symm]
    · simp only [rootedForm, if_neg h, if_neg (fun v => h (Or.symm v))]
      rw [sform_comm, real_inner_comm (x k) (x j)]
  have share (i j k : Fin 10) (hd : Distinct3 i j k) : edgeShare C L x j i k = edgeShare C L x i j k := by
    obtain ⟨hij,hik,hjk⟩ := hd
    obtain ⟨ht,_,_,hs,_⟩ := pairChk_eq C L i j (hpair i j hij)
    unfold edgeShare
    rw [ht, (hs k k.isLt (fun h => hik (Fin.ext h.symm)) (fun h => hjk (Fin.ext h.symm))).2,
      real_inner_comm (x j) (x i)]
  constructor
  · intro i j k hd
    simp only [triangleSlack,tripleValue,share i j k hd,root k i j,(hpt i j k hd).1]
    ring
  · intro i j k hd
    simp only [triangleSlack,tripleValue,share j k i ⟨hd.2.2,hd.1.symm,hd.2.1.symm⟩,
      root i j k,(hpt i j k hd).2]
    ring

theorem sum_triangleSlack (C : Cert) (L : Lab) (hL : labOk C L = true) (x : Fin 10 → E4) :
    dsum3 (triangleSlack C L x) = 6 * ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, triangleSlack C L x i j k :=
  ordered_eq_six_sorted _ (triangleSlack_symmetry C L hL x).1 (triangleSlack_symmetry C L hL x).2

end
end Riesz10S3.HarmonicRetained
