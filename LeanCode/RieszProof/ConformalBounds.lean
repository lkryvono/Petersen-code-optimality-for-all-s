import RieszProof.ConformalSecant
import RieszProof.MomentsCloud

noncomputable section
namespace Riesz10S3
open Finset Moments

theorem secant_remainder_sq_le {t : ℝ} (ht : t ≤ 0.57) :
    (secantRemainder t)^2 ≤ 2.75 * j (3*(1+t)) := by
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 23-18*t := by linarith
  have h₃ : 0 < 6-3*(1+t) := by linarith
  have h₄ : 0 < 41-6*(3*(1+t)) := by linarith
  have hj : 0 ≤ j (3*(1+t)) := by unfold j L; positivity
  have hiden : (secantRemainder t)^2 =
      (5*(23-18*t)/(54*(1-t))) * j (3*(1+t)) := by
    unfold secantRemainder j L
    rw [show 6-3*(1+t) = 3*(1-t) by ring, show 41-6*(3*(1+t)) = 23-18*t by ring]
    field_simp [h₁.ne', h₂.ne']
    ring_nf
    field_simp [show 23 - t*18 ≠ 0 by linarith]
    ring
  rw [hiden]
  apply mul_le_mul_of_nonneg_right _ hj
  exact (div_le_iff₀ (mul_pos (by norm_num) h₁)).mpr (by linarith)

private theorem pair_sum_add_sq (z : Fin 10 → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, (z i + z j)^2) =
      8*(∑ i, (z i)^2) + (∑ i, z i)^2 := by
  have h := sum_ordered_sym (fun i j => (z i + z j)^2) (fun i j => by rw [add_comm])
  have hd : (∑ i, (z i+z i)^2) = 4*∑ i, (z i)^2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hfull : (∑ i, ∑ j, (z i+z j)^2) = 20*(∑ i, (z i)^2) + 2*(∑ i, z i)^2 := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul]
    ring
  rw [hd, hfull] at h
  linarith

def harmonicJ (X : Cloud) : ℝ := ∑ e ∈ edges, j (shiftedDot X e)

theorem secant_square_sum_bound {X : Cloud}
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57) :
    (∑ q ∈ edges, (secantRemainder (inner ℝ (X q.1) (X q.2)))^2) ≤ 2.75 * harmonicJ X := by
  unfold harmonicJ
  rw [mul_sum]
  exact sum_le_sum fun q hq => secant_remainder_sq_le (hcap _ _ (mem_Ioi.mp (mem_sigma.mp hq).2))

theorem directional_secant_bound {X : Cloud} {e : Point} (he : ‖e‖ = 1)
    {ρ : ℝ} (hcent : ∑ i, X i = ρ • e)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57) :
    (directionalSecantRemainder e X)^2 ≤
      2.75 * harmonicJ X * (8 * directionalVariance e X + ρ^2) := by
  let r (q : EdgeIndex) := secantRemainder (inner ℝ (X q.1) (X q.2))
  let z (i : Fin 10) := inner ℝ e (X i)
  have hj := secant_square_sum_bound hcap
  have hsum : ∑ i, z i = ρ := by
    simp only [z, ← inner_sum, hcent, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
  have hs := sum_mul_sq_le_sq_mul_sq edges r (fun q => z q.1 + z q.2)
  have hv : (∑ q ∈ edges, (z q.1 + z q.2)^2) = 8 * directionalVariance e X + ρ^2 := by
    change (∑ q ∈ edges, (z q.1 + z q.2)^2) = 8*(∑ i, (z i)^2) + ρ^2
    simpa only [edges, sum_sigma, hsum] using pair_sum_add_sq z
  have hnon : 0 ≤ 8 * directionalVariance e X + ρ^2 := by
    unfold directionalVariance; positivity
  rw [hv] at hs
  exact (by simpa only [r, z, edges, sum_sigma, directionalSecantRemainder] using hs :
    (directionalSecantRemainder e X)^2 ≤
      (∑ q ∈ edges, (r q)^2) * (8 * directionalVariance e X + ρ^2)) |>.trans
      (mul_le_mul_of_nonneg_right hj hnon)

end Riesz10S3

