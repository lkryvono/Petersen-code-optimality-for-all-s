import RieszProof.Basic
import RieszProof.MatchingC11E11Bound
import RieszProof.MatchingC11E12Bound
import RieszProof.MatchingCertOrdered
import Certificates.CellEP3P2P2.Bound

noncomputable section
namespace Riesz10S3.Exceptional
open Finset S3N10 N10Cert.EP3P2P2 CAP.ThreePoint HarmonicRetained

private abbrev dot (X : Cloud) (i j : Fin 10) := inner ℝ (X i) (X j)

private theorem oriented {X : Cloud} (hX : IsConfiguration X)
    (hI : ∀ i j : Fin 10, i ≠ j → InIv cert (lab.tyc i j) (dot X i j))
    (hc : ∀ i j : Fin 10, i ≠ j → dot X i j ≤ 0.485)
    {i j k : Fin 10} (hd : Distinct3 i j k) {q : ℕ} (hp : lab.ptc i j k = q)
    (hq : q = 11 ∨ q = 12) (ho : ordChk lab (cert.pat q) i j k = true) :
    1/20000 ≤ triangleSlack cert lab X i j k := by
  obtain ⟨hij,hik,hjk⟩ := hd
  obtain ⟨c1,c2,c3,t1,t2,t3,s1,s2,s3⟩ := ordChk_eq lab _ i j k ho
  have ty (a b : Fin 10) (hne : a ≠ b) : lab.tyc b a = lab.tyc a b :=
    (pairChk_eq cert lab a b (labOk_pair cert lab lab_ok a b hne)).1
  have eqn : triangleSlack cert lab X i j k =
      lam cert (cert.pat q) (dot X i j) (dot X i k) (dot X j k) - ((cert.pat q).cst:ℝ)/2^40 := by
    unfold triangleSlack tripleValue rootedForm edgeShare lam dot
    rw [hp, ← c1, ← c2, ← c3, ← t1, ← t2, ← t3, ← s1, ← s2, ← s3]
    simp only [hij,hij.symm,hik,hik.symm,hjk,hjk.symm,or_self,if_false,
      ty i j hij, ty i k hik, ty j k hjk,
      show inner ℝ (X j) (X i) = inner ℝ (X i) (X j) from real_inner_comm _ _,
      show inner ℝ (X k) (X i) = inner ℝ (X i) (X k) from real_inner_comm _ _,
      show inner ℝ (X k) (X j) = inner ℝ (X j) (X k) from real_inner_comm _ _]
  rw [eqn]
  have h1 := hI i j hij
  have h2 := hI i k hik
  have h3 := hI j k hjk
  rw [t1] at h1; rw [t2] at h2; rw [t3] at h3
  have cap : dot X i j ≤ 485/1000 ∧ dot X i k ≤ 485/1000 ∧ dot X j k ≤ 485/1000 :=
    ⟨by linarith only [hc i j hij], by linarith only [hc i k hik], by linarith only [hc j k hjk]⟩
  have hg := S3N10.gram3_nonneg (hX.1 i) (hX.1 j) (hX.1 k)
  rcases hq with rfl | rfl
  · exact C11.E11.bound _ _ _ h1 h2 h3 cap hg
  · exact C11.E12.bound _ _ _ h1 h2 h3 cap hg

private def selected (i j k : Fin 10) : ℕ :=
  if lab.ptc i j k = 11 ∨ lab.ptc i j k = 12 then 1 else 0

private theorem selected_count : (∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, selected i j k) = 30 := by
  decide +kernel

private theorem sorted_price {X : Cloud} (hX : IsConfiguration X)
    (hI : ∀ i j : Fin 10, i ≠ j → InIv cert (lab.tyc i j) (dot X i j))
    (hc : ∀ i j : Fin 10, i ≠ j → dot X i j ≤ 0.485)
    (i j k : Fin 10) (hij : i<j) (hjk : j<k) :
    (selected i j k:ℝ)/20000 ≤ triangleSlack cert lab X i j k := by
  let q := lab.ptc i j k
  have ik := (hij.trans hjk).ne
  have d : Distinct3 i j k := ⟨hij.ne,ik,hjk.ne⟩
  by_cases hp : q=11 ∨ q=12
  · have hsel : selected i j k = 1 := if_pos hp
    rw [hsel,Nat.cast_one]
    obtain ⟨_, ⟨p132,p213,p231,p312,p321⟩, ord⟩ :=
      triChk_eq cert lab i j k (labOk_tri cert lab lab_ok i j k hij hjk)
    obtain ⟨ab,bc⟩ := triangleSlack_symmetry cert lab lab_ok X
    have ijk := bc i j k d
    have jik := ab i j k d
    have jki := (bc j i k ⟨hij.ne.symm,hjk.ne,ik⟩).trans jik
    have kij := (ab i k j ⟨ik,hij.ne,hjk.ne.symm⟩).trans ijk
    have kji := (bc k i j ⟨ik.symm,hjk.ne.symm,hij.ne⟩).trans kij
    rcases ord with h | h | h | h | h | h
    · exact oriented hX hI hc d rfl hp h
    · exact ijk ▸ oriented hX hI hc ⟨ik,hij.ne,hjk.ne.symm⟩ p132 hp h
    · exact jik ▸ oriented hX hI hc ⟨hij.ne.symm,hjk.ne,ik⟩ p213 hp h
    · exact jki ▸ oriented hX hI hc ⟨hjk.ne,hij.ne.symm,ik.symm⟩ p231 hp h
    · exact kij ▸ oriented hX hI hc ⟨ik.symm,hjk.ne.symm,hij.ne⟩ p312 hp h
    · exact kji ▸ oriented hX hI hc ⟨hjk.ne.symm,ik.symm,hij.ne.symm⟩ p321 hp h
  · have hsel : selected i j k = 0 := if_neg hp
    simpa only [hsel,Nat.cast_zero,zero_div] using
      (cell_terms_nonnegative cert lab cert_ok lab_ok slack_all X hX.1 hI).2 i j k d

/-- The two priced physical patterns of EP3P2P2 contribute exactly 30 increments
of 1/20000 to the guaranteed harmonic triangle slack. -/
theorem triangle_reserve {X : Cloud} (hX : IsConfiguration X)
    (hI : ∀ i j : Fin 10, i ≠ j → InIv cert (lab.tyc i j) (inner ℝ (X i) (X j)))
    (hc : ∀ i j : Fin 10, i ≠ j → inner ℝ (X i) (X j) ≤ 0.485) :
    0.0015 ≤ ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, triangleSlack cert lab X i j k := by
  have hs := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=Ioi i) fun j hj =>
    sum_le_sum (s:=Ioi j) fun k hk => sorted_price hX hI hc i j k (mem_Ioi.mp hj) (mem_Ioi.mp hk)
  simp only [← sum_div, ← Nat.cast_sum, selected_count, Nat.cast_ofNat] at hs
  linarith only [hs]

#print axioms triangle_reserve

end Riesz10S3.Exceptional
