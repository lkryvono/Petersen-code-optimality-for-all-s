import RieszProof.Conformal
import RieszProof.Geometry

noncomputable section
namespace Riesz10S3
open Finset

theorem paired_endpoints (w : Fin 10 → Fin 10 → ℝ) (z : Fin 10 → ℝ)
    (hw : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j ∈ Ioi i, w i j * (z i + z j)) =
    (∑ i, (∑ j, w i j) * z i) - ∑ i, w i i * z i := by
  have hpair := sum_ordered_sym (fun i j => w i j * (z i + z j))
    (fun i j => by rw [hw i j, add_comm])
  have hswap : (∑ i, ∑ j, w i j * z j) = ∑ i, ∑ j, w i j * z i := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hw j i]
  have hfull : (∑ i, ∑ j, w i j * (z i + z j)) = 2*∑ i, (∑ j, w i j)*z i := by
    simp only [mul_add, sum_add_distrib, hswap, sum_mul]; ring
  have hdiag : (∑ i, w i i*(z i + z i)) = 2*∑ i, w i i*z i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hfull, hdiag] at hpair
  linarith

def directionalVariance (e : Point) (X : Cloud) : ℝ := ∑ i, (inner ℝ e (X i))^2

def secantRemainder (t : ℝ) : ℝ := (t + 2/3)*(t - 1/6)/(1-t)

def directionalSecantRemainder (e : Point) (X : Cloud) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, secantRemainder (inner ℝ (X i) (X j)) *
    (inner ℝ e (X i) + inner ℝ e (X j))

theorem dist_harmonic_secant {X : Cloud} (hX : IsConfiguration X)
    {i j : Fin 10} (hij : i ≠ j) : dist (X i) (X j) ^ (-2:ℝ) =
    0.54 + 0.36 * inner ℝ (X i) (X j) + 0.36 * secantRemainder (inner ℝ (X i) (X j)) := by
  have hd : dist (X i) (X j)^2 = 2*(1-inner ℝ (X i) (X j)) := by
    rw [dist_eq_norm, norm_sub_sq_real, hX.1 i, hX.1 j]; ring
  have hx : 1-inner ℝ (X i) (X j) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hd
    exact (sq_pos_of_pos (dist_pos.mpr (hX.2.ne hij))).ne' hd
  have hw := dist_weight_inner hX 1 i j
  rw [mul_one, Real.rpow_neg_one, Real.rpow_neg_one] at hw
  rw [hw, secantRemainder]
  field_simp
  ring

/-- The exact directional secant decomposition when the centroid sum equals ρe. -/
theorem directional_centroid_secant {X : Cloud} (hX : IsConfiguration X) {e : Point}
    (he : ‖e‖ = 1) {ρ : ℝ} (hcent : ∑ i, X i = ρ • e) :
    directionalForce 1 e X = 0.36*(12.5 + directionalVariance e X)*ρ +
      0.36*directionalSecantRemainder e X := by
  let z (i : Fin 10) := inner ℝ e (X i)
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  have hs : ∑ i, z i = ρ := by
    simp only [z, ← inner_sum, hcent, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
  have hrow (i) : ∑ j, t i j = ρ*z i := by
    simp only [t, z, ← inner_sum, hcent, real_inner_smul_right, real_inner_comm (X i) e]
  have hdiag (i) : t i i = 1 := by simp [t, hX.1]
  have hconst : (∑ i, ∑ j ∈ Ioi i, (z i + z j)) = 9*ρ := by
    have h := paired_endpoints (fun _ _ => 1) z fun _ _ => rfl
    simp [← mul_sum, hs] at h
    linarith
  have hdot : (∑ i, ∑ j ∈ Ioi i, t i j*(z i + z j)) = ρ*directionalVariance e X - ρ := by
    have h := paired_endpoints t z (fun i j => real_inner_comm _ _)
    simp only [hrow, hdiag, one_mul, hs, mul_assoc, ← mul_sum] at h
    simpa [directionalVariance, z, sq] using h
  have hdecomp : directionalForce 1 e X =
      0.54*(∑ i, ∑ j ∈ Ioi i, (z i + z j)) + 0.36*(∑ i, ∑ j ∈ Ioi i, t i j*(z i + z j)) +
      0.36*directionalSecantRemainder e X := by
    simp only [directionalForce, directionalSecantRemainder, mul_one, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [dist_harmonic_secant hX (mem_Ioi.mp hj).ne]
    dsimp only [z,t]; ring
  rw [hdecomp, hconst, hdot]
  ring

end Riesz10S3

