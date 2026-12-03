import RieszProof.SlabTriangle

noncomputable section
namespace Riesz10S3.Slabs
open Finset S3N10 N10Cert.S2 HarmonicRetained

private theorem mmo_count :
    (∑ i : Fin 10, ∑ j ∈ Ioi i, ∑ _k ∈ Ioi j, if j<2 then (1:ℝ) else 0) = 8 := by
  have h : (∑ i : Fin 10, ∑ j ∈ Ioi i, ∑ _k ∈ Ioi j, if j<2 then (1:ℕ) else 0) = 8 := by decide +kernel
  exact_mod_cast h

private theorem sum_moo (X : Cloud) :
    (∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j,
      if i<2 ∧ 2≤j.val then gramDet X i j k else 0) = ordinaryDetSum X 0 + ordinaryDetSum X 1 := by
  have row (i : Fin 10) : (∑ j ∈ Ioi i, ∑ k ∈ Ioi j,
      if i<2 ∧ 2≤j.val then gramDet X i j k else 0) =
      if i<2 then ordinaryDetSum X i else 0 := by
    by_cases h : i<2
    · rw [if_pos h, ← filter_lt_eq_Ioi, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      by_cases h₂ : 2≤j.val
      · have hij : i<j := by omega
        simp [h,hij,h₂]
      · simp [h,h₂]
    · simp [h]
  simp only [row]
  have each (i : Fin 10) : (if i<2 then ordinaryDetSum X i else 0) =
      (if i=0 then ordinaryDetSum X 0 else 0) + (if i=1 then ordinaryDetSum X 1 else 0) := by
    by_cases h : i=0
    · subst i; simp
    by_cases h' : i=1
    · subst i; simp
    have hh : ¬i<2 := by omega
    simp [h,h',hh]
  simp only [each,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem sorted_triangle_sum (X : Cloud) :
    (∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, sortedTrianglePrice X i j k) =
      8/25000 + (ordinaryDetSum X 0 + ordinaryDetSum X 1)/40000 := by
  have split (i j k : Fin 10) : sortedTrianglePrice X i j k =
      (if j<2 then (1:ℝ) else 0)/25000 +
      (if i<2 ∧ 2≤j.val then gramDet X i j k else 0)/40000 := by
    by_cases hj : j<2
    · have hneg : ¬2≤j.val := by omega
      simp [sortedTrianglePrice,hj,hneg]
    · have hn : 2≤j.val := by omega
      by_cases hi : i<2 <;> simp [sortedTrianglePrice,hj,hn,hi]
  simp only [split, sum_add_distrib, ← sum_div, mmo_count, sum_moo]

theorem sorted_triangle_slack_gt {X : Cloud} (hX : IsConfiguration X) (hc : S2Cell X)
    (hcap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485)
    (hF : frameDefect X < 0.927) :
    0.00094 < ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, triangleSlack cert lab X i j k := by
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := Ioi i) fun j hj =>
    sum_le_sum (s := Ioi j) fun k hk => sorted_s2_price hX hc hcap i j k (mem_Ioi.mp hj) (mem_Ioi.mp hk)
  rw [sorted_triangle_sum] at hs
  have hd := (hc 0 1 (by decide)).2
  change 100*inner ℝ (X 0) (X 1) ≤ (-86:ℤ) at hd
  have hd01 : inner ℝ (X 0) (X 1) ≤ -0.86 := by exact_mod_cast (show inner ℝ (X 0) (X 1) ≤ -0.86 by norm_num at hd; linarith)
  have d0 := ordinary_det_gt hX (a := 0) (b := 1) (Or.inl ⟨rfl,rfl⟩) hd01 hF
  have hd10 : inner ℝ (X 1) (X 0) ≤ -0.86 := (by rwa [real_inner_comm])
  have d1 := ordinary_det_gt hX (a := 1) (b := 0) (Or.inr ⟨rfl,rfl⟩) hd10 hF
  linarith only [hs,d0,d1]

end Riesz10S3.Slabs

