import RieszProof.ConformalBounds

noncomputable section
namespace Riesz10S3
open Finset Moments

private theorem product_pairs (z : Fin 10 → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, z i*z j) = ((∑ i, z i)^2 - ∑ i, (z i)^2)/2 := by
  have h := sum_ordered_sym (fun i j => z i*z j) (fun i j => mul_comm _ _)
  simp only [← mul_sum, ← sum_mul, ← sq] at h
  simp only [← mul_sum]
  linarith

def frameVector (e : Point) (X : Cloud) : Point := ∑ i, inner ℝ e (X i) • X i

private theorem variance_nonneg (e : Point) (X : Cloud) : 0 ≤ directionalVariance e X := by
  unfold directionalVariance; positivity

theorem frameVector_sq_le {e : Point} {X : Cloud} {A : ℝ} (hA : 0 ≤ A)
    (hmax : ∀ u : Point, ‖u‖ = 1 → directionalVariance u X ≤ A) :
    ‖frameVector e X‖^2 ≤ A * directionalVariance e X := by
  let v := frameVector e X
  by_cases hv : v = 0
  · change ‖v‖^2 ≤ _
    simpa [hv] using mul_nonneg hA (variance_nonneg e X)
  let u := ‖v‖⁻¹ • v
  have hnorm := norm_ne_zero_iff.mpr hv
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm]
  have hinner : inner ℝ u v = ‖v‖ := by
    simp [u, real_inner_smul_left, sq, mul_assoc, ← mul_assoc, hnorm]
  have hterm : (∑ i, inner ℝ e (X i) * inner ℝ u (X i)) = ‖v‖ := by
    simpa only [v, frameVector, inner_sum, real_inner_smul_right] using hinner
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => inner ℝ e (X i)) (fun i => inner ℝ u (X i))
  rw [hterm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hmax u hu) (variance_nonneg e X)).trans_eq (mul_comm _ _))

private theorem frameVector_product_pairs (e : Point) {X : Cloud} (hX : IsConfiguration X) :
    (∑ i, ∑ j ∈ Ioi i, inner ℝ (X i) (X j) * inner ℝ e (X i) * inner ℝ e (X j)) =
    (‖frameVector e X‖^2 - directionalVariance e X)/2 := by
  let z (i : Fin 10) := inner ℝ e (X i)
  let w (i j : Fin 10) := inner ℝ (X i) (X j) * z i * z j
  have h := sum_ordered_sym w (fun i j => by
    simp only [w, real_inner_comm (X i) (X j)]; ring)
  have hd : (∑ i, w i i) = directionalVariance e X := by
    simp [w, z, hX.1, directionalVariance, sq]
  have hf : ‖frameVector e X‖^2 = ∑ i, ∑ j, w i j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [frameVector, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      dsimp only [w, z]
      rw [show inner ℝ (X j) (X i) = inner ℝ (X i) (X j) from real_inner_comm _ _]
      ring
  rw [← hf, hd] at h
  change (∑ i, ∑ j ∈ Ioi i, w i j) = _
  linarith

def crossResidual (e : Point) (X : Cloud) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, secantRemainder (inner ℝ (X i) (X j)) * inner ℝ e (X i) * inner ℝ e (X j)

theorem cross_secant {X : Cloud} (hX : IsConfiguration X) (e : Point) :
    boostCross e X = 0.27*(inner ℝ e (∑ i, X i))^2 +
      0.18*(‖frameVector e X‖^2 - 2.5*directionalVariance e X) + 0.36*crossResidual e X := by
  let z (i : Fin 10) := inner ℝ e (X i)
  have hd : (∑ i, ∑ j ∈ Ioi i, z i*z j) =
      ((inner ℝ e (∑ i, X i))^2 - directionalVariance e X)/2 := by
    simpa only [directionalVariance, z, inner_sum] using product_pairs z
  have hpart : boostCross e X =
      0.54*(∑ i, ∑ j ∈ Ioi i, z i*z j) +
      0.36*(∑ i, ∑ j ∈ Ioi i, inner ℝ (X i) (X j)*z i*z j) +
      0.36*crossResidual e X := by
    simp only [boostCross, crossResidual, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [dist_harmonic_secant hX (mem_Ioi.mp hj).ne]; dsimp only [z]; ring
  rw [hpart, hd, frameVector_product_pairs e hX]
  ring

theorem crossResidual_bound {X : Cloud} (e : Point)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.57) :
    (crossResidual e X)^2 ≤ 2.75*harmonicJ X*(directionalVariance e X)^2/2 := by
  let r (q : EdgeIndex) := secantRemainder (inner ℝ (X q.1) (X q.2))
  let z (i : Fin 10) := inner ℝ e (X i)
  have h := sum_mul_sq_le_sq_mul_sq edges r (fun q => z q.1*z q.2)
  have horig : (∑ q ∈ edges, r q * (z q.1*z q.2)) = crossResidual e X := by
    simp only [r,z,edges,sum_sigma,crossResidual,mul_assoc]
  rw [horig] at h
  have hsq : (∑ q ∈ edges, (z q.1*z q.2)^2) ≤ (directionalVariance e X)^2/2 := by
    simp only [edges, sum_sigma, mul_pow]
    rw [product_pairs (fun i => (z i)^2)]
    change ((directionalVariance e X)^2 - _) / 2 ≤ _
    have hn : 0 ≤ ∑ i, ((z i)^2)^2 := by positivity
    linarith
  have hnj : 0 ≤ 2.75*harmonicJ X :=
    (sum_nonneg fun q _ => sq_nonneg _).trans (secant_square_sum_bound hcap)
  exact h.trans ((mul_le_mul (secant_square_sum_bound hcap) hsq
    (sum_nonneg fun _ _ => sq_nonneg _) hnj).trans_eq (by ring))

end Riesz10S3

