import RieszProof.SlabDeterminants
import RieszProof.MatchingC11S0Bound
import RieszProof.MatchingC11S1Bound
import RieszProof.MatchingCertRetained
import Certificates.CellS2.Bound

noncomputable section
namespace Riesz10S3.Slabs
open Finset S3N10 N10Cert.S2 CAP.ThreePoint HarmonicRetained

abbrev S2Cell (X : Cloud) := InCell 100 (ivS (-90, -86) (-90, 57) (-90, 57)) X

theorem s2_inIv {X : Cloud} (hc : S2Cell X) (i j : Fin 10) (hij : i ≠ j) :
    InIv cert (lab.tyc i j) (inner ℝ (X i) (X j)) :=
  inIv_of_inCell cert lab 100 _ (by decide +kernel) X hc i j hij

private def sortedPattern (i j : Fin 10) := if j < 2 then 0 else if i < 2 then 1 else 2

private theorem s2_order : ∀ i j k : Fin 10, i<j → j<k →
    let q := sortedPattern i j
    lab.ptc i j k = q ∧ ordChk lab (cert.pat q) i j k = true := by decide +kernel

private theorem sorted_lam (X : Cloud) (i j k : Fin 10) (hij : i<j) (hjk : j<k) :
    triangleSlack cert lab X i j k =
      lam cert (cert.pat (sortedPattern i j)) (inner ℝ (X i) (X j))
        (inner ℝ (X i) (X k)) (inner ℝ (X j) (X k)) -
      ((cert.pat (sortedPattern i j)).cst : ℝ)/2^40 := by
  have hik := hij.trans hjk
  obtain ⟨hpat,ho⟩ := s2_order i j k hij hjk
  obtain ⟨c1,c2,c3,t1,t2,t3,s1,s2,s3⟩ := ordChk_eq lab _ i j k ho
  have ty (a b : Fin 10) (hne : a ≠ b) : lab.tyc b a = lab.tyc a b :=
    (pairChk_eq cert lab a b (labOk_pair cert lab lab_ok a b hne)).1
  unfold triangleSlack tripleValue rootedForm edgeShare lam
  rw [hpat, ← c1, ← c2, ← c3, ← t1, ← t2, ← t3, ← s1, ← s2, ← s3]
  simp only [hij.ne, hij.ne', hjk.ne, hjk.ne', hik.ne, hik.ne', or_self, if_false,
    ty i j hij.ne, ty i k hik.ne, ty j k hjk.ne,
    show inner ℝ (X j) (X i) = inner ℝ (X i) (X j) from real_inner_comm _ _,
    show inner ℝ (X k) (X i) = inner ℝ (X i) (X k) from real_inner_comm _ _,
    show inner ℝ (X k) (X j) = inner ℝ (X j) (X k) from real_inner_comm _ _]

def sortedTrianglePrice (X : Cloud) (i j k : Fin 10) : ℝ :=
  if j < 2 then 1/25000 else if i < 2 then gramDet X i j k/40000 else 0

/-- C11 applied to the exact endpoint-ordered labels of every increasing S2 triple. -/
theorem sorted_s2_price {X : Cloud} (hX : IsConfiguration X) (hc : S2Cell X)
    (hcap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485)
    (i j k : Fin 10) (hij : i<j) (hjk : j<k) :
    sortedTrianglePrice X i j k ≤ triangleSlack cert lab X i j k := by
  have hik := hij.trans hjk
  have ho := (s2_order i j k hij hjk).2
  obtain ⟨_,_,_,t1,t2,t3,_,_,_⟩ := ordChk_eq lab _ i j k ho
  have h₁ := s2_inIv hc i j hij.ne
  have h₂ := s2_inIv hc i k hik.ne
  have h₃ := s2_inIv hc j k hjk.ne
  rw [t1] at h₁; rw [t2] at h₂; rw [t3] at h₃
  have hg := S3N10.gram3_nonneg (hX.1 i) (hX.1 j) (hX.1 k)
  by_cases hm : j < 2
  · rw [sorted_lam X i j k hij hjk]
    simp only [sortedTrianglePrice, sortedPattern, if_pos hm] at *
    apply C11.S0.bound _ _ _ h₁ h₂ h₃
    · exact ⟨by linarith only [hcap i j hij], by linarith only [hcap i k hik], by linarith only [hcap j k hjk]⟩
    · exact hg
  by_cases hn : i < 2
  · rw [sorted_lam X i j k hij hjk]
    simp only [sortedTrianglePrice, sortedPattern, if_neg hm, if_pos hn] at *
    apply C11.S1.bound _ _ _ h₁ h₂ h₃
    exact hg
  · simp only [sortedTrianglePrice, if_neg hm, if_neg hn]
    exact (cell_terms_nonnegative cert lab cert_ok lab_ok slack_all X hX.1 (s2_inIv hc)).2
      i j k ⟨hij.ne,hik.ne,hjk.ne⟩

end Riesz10S3.Slabs

