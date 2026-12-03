import RieszProof.FrameVariance
import RieszProof.ConformalCross

noncomputable section
namespace Riesz10S3.Slabs
open Finset

def gramDet (X : Cloud) (a i j : Fin 10) : ℝ :=
  let u := inner ℝ (X a) (X i)
  let v := inner ℝ (X a) (X j)
  let t := inner ℝ (X i) (X j)
  1 + 2*u*v*t - u^2-v^2-t^2

private theorem gram_sym (X : Cloud) (a i j : Fin 10) : gramDet X a i j = gramDet X a j i := by
  simp only [gramDet, real_inner_comm (X i) (X j)]
  ring

private theorem gram_diag {X : Cloud} (hu : ∀ i, ‖X i‖ = 1) (a i : Fin 10) :
    gramDet X a i i = 0 := by simp [gramDet, hu]; ring

private theorem gram_root_self {X : Cloud} (hu : ∀ i, ‖X i‖ = 1) (a i : Fin 10) :
    gramDet X a a i = 0 := by simp [gramDet,hu]; ring

private theorem dot_square_sum {X : Cloud} (hu : ∀ i, ‖X i‖ = 1) :
    (∑ i, ∑ j, (inner ℝ (X i) (X j))^2) = frameDefect X + 25 := by
  have h := sum_ordered_sym (fun i j => (inner ℝ (X i) (X j))^2)
    (fun i j => congrArg (fun t : ℝ => t^2) (real_inner_comm _ _))
  simp only [sum_pair_inner_sq_of_unit hu] at h
  have hd : (∑ i, (inner ℝ (X i) (X i))^2) = 10 := by simp [hu]
  rw [hd] at h
  linarith

private theorem projected_moment (X : Cloud) (a : Fin 10) :
    (∑ i, ∑ j, inner ℝ (X a) (X i)*inner ℝ (X a) (X j)*inner ℝ (X i) (X j)) =
      ‖frameVector (X a) X‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [frameVector, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [show inner ℝ (X i) (X j) = inner ℝ (X j) (X i) from real_inner_comm _ _]
    ring

theorem total_det_sum {X : Cloud} (hu : ∀ i, ‖X i‖ = 1) (a : Fin 10) :
    (∑ i, ∑ j ∈ Ioi i, gramDet X a i j) =
      (75 - frameDefect X - 20*directionalVariance (X a) X + 2*‖frameVector (X a) X‖^2)/2 := by
  have h := sum_ordered_sym (gramDet X a) (gram_sym X a)
  simp only [gram_diag hu, sum_const_zero, zero_add] at h
  have he : (∑ i, ∑ j, gramDet X a i j) =
      100 + 2*(∑ i, ∑ j, inner ℝ (X a) (X i)*inner ℝ (X a) (X j)*inner ℝ (X i) (X j))
         - 20*directionalVariance (X a) X - ∑ i, ∑ j, (inner ℝ (X i) (X j))^2 := by
    simp only [gramDet, directionalVariance, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [projected_moment, dot_square_sum hu] at he
  linarith

private theorem directional_frame_lower {X : Cloud} (a : Fin 10) (hu : ∀ i, ‖X i‖ = 1) :
    (directionalVariance (X a) X)^2 ≤ ‖frameVector (X a) X‖^2 := by
  have hi : inner ℝ (X a) (frameVector (X a) X) = directionalVariance (X a) X := by
    simp only [frameVector, directionalVariance, inner_sum, real_inner_smul_right, sq]
  have h := abs_real_inner_le_norm (X a) (frameVector (X a) X)
  rw [hu, one_mul, hi] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

theorem partner_det_sum_le (X : Cloud) (a b : Fin 10) :
    (∑ j, gramDet X a b j) ≤ (1 - (inner ℝ (X a) (X b))^2) *
      (10 - directionalVariance (X a) X) := by
  have hp (j : Fin 10) : gramDet X a b j ≤
      (1 - (inner ℝ (X a) (X b))^2)*(1 - (inner ℝ (X a) (X j))^2) := by
    unfold gramDet
    nlinarith only [sq_nonneg (inner ℝ (X b) (X j) - inner ℝ (X a) (X b)*inner ℝ (X a) (X j))]
  simpa only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one, directionalVariance] using sum_le_sum (s := (univ : Finset (Fin 10))) (fun j _ => hp j)

def ordinaryDetSum (X : Cloud) (a : Fin 10) : ℝ :=
  ∑ i, if 2 ≤ i.val then ∑ j ∈ Ioi i, gramDet X a i j else 0

private theorem remove_partner {X : Cloud} (hu : ∀ i, ‖X i‖ = 1) {a b : Fin 10}
    (hab : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) :
    (∑ i, ∑ j ∈ Ioi i, gramDet X a i j) = ordinaryDetSum X a + ∑ j, gramDet X a b j := by
  let g (i : Fin 10) := ∑ j ∈ Ioi i, gramDet X a i j
  have hp : (∑ i, g i) = g 0 + g 1 + ordinaryDetSum X a := by
    have hd (i : Fin 10) : g i = (if i=0 then g 0 else 0) +
        (if i=1 then g 1 else 0) + (if 2 ≤ i.val then g i else 0) := by
      by_cases h₀ : i=0
      · subst i; simp
      by_cases h₁ : i=1
      · subst i; simp
      have h₂ : 2 ≤ i.val := by omega
      simp [h₀,h₁,h₂]
    calc
      _ = ∑ i, ((if i=0 then g 0 else 0) + (if i=1 then g 1 else 0) +
          (if 2 ≤ i.val then g i else 0)) := sum_congr rfl fun i _ => hd i
      _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ordinaryDetSum, g]
  have hrow (i : Fin 10) (hi : i < 2) : g i = ∑ j, gramDet X a i j := by
    change (∑ j ∈ Ioi i, gramDet X a i j) = _
    rw [← filter_lt_eq_Ioi, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · have small : j<2 := by omega
      have hf : a=i ∨ a=j ∨ i=j := by rcases hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega
      symm
      rcases hf with h | h | h
      · subst i; exact gram_root_self hu _ _
      · subst j; rw [gram_sym]; exact gram_root_self hu _ _
      · subst j; exact gram_diag hu _ _
  change (∑ i, g i) = _
  rw [hp, hrow 0 (by decide), hrow 1 (by decide)]
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [gram_root_self hu, add_comm]

/-- The S2 determinant payment at either marked root. -/
theorem ordinary_det_gt {X : Cloud} (hX : IsConfiguration X) {a b : Fin 10}
    (hab : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) (hdeep : inner ℝ (X a) (X b) ≤ -0.86)
    (hF : frameDefect X < 0.927) : 12.4 < ordinaryDetSum X a := by
  let μ := directionalVariance (X a) X
  have hm := variance_bounds_of_frame hX.1 hF (hX.1 a)
  have h0 : 0 ≤ 10-μ := by dsimp only [μ]; linarith only [hm.2]
  have hs : 1-(inner ℝ (X a) (X b))^2 ≤ 1-(0.86:ℝ)^2 := by
    nlinarith only [hdeep, sq_nonneg (inner ℝ (X a) (X b)+0.86)]
  have hpay : (∑ j, gramDet X a b j) ≤ (1-(0.86:ℝ)^2)*(10-1.66) := calc
    _ ≤ _ := partner_det_sum_le X a b
    _ ≤ (1-(0.86:ℝ)^2)*(10-μ) := mul_le_mul_of_nonneg_right hs h0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [μ]; linarith only [hm.1]) (by norm_num)
  have hr := remove_partner hX.1 hab
  have ht := total_det_sum hX.1 a
  have hf := directional_frame_lower a hX.1
  nlinarith only [hr,ht,hf,hF,hpay,hm.2,sq_nonneg (directionalVariance (X a) X-3.34)]

end Riesz10S3.Slabs

