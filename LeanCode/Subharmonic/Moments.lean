import Subharmonic.Reference
import CAP.Schema.LP.Sphere3

/-! The first two moment differences and the three positive definite kernels
used by the interpolated ordinary-cell prices. -/
noncomputable section
namespace Subharmonic
open Finset
open Riesz10S3 (centroidSq frameDefect)

theorem pairSum_constant (a : ℝ) : pairSum (fun _ _ => a) = 45*a := by
  simpa only [pairSum, S3N10.CellP.pairSum, filter_lt_eq_Ioi] using S3N10.CellP.pairSum_const a

private theorem sum_quadratic {X : Cloud} (hX : UnitCloud X) (a b c : ℝ) :
    pairSum (fun i j => a + b * inner ℝ (X i) (X j) + c * (inner ℝ (X i) (X j))^2) =
      45*a + b*((centroidSq X - 10)/2) + c*((frameDefect X + 15)/2) := by
  have hc := pairSum_constant a
  simpa only [pairSum, sum_add_distrib, ← mul_sum, Riesz10S3.sum_pair_inner_of_unit hX,
    Riesz10S3.sum_pair_inner_sq_of_unit hX] using congrArg
      (fun t => t + b * ((centroidSq X - 10)/2) + c * ((frameDefect X + 15)/2)) hc

theorem moment_one {X : Cloud} (hX : UnitCloud X) :
    delta X (fun v => v^1) = centroidSq X/4 := by
  have h := sum_quadratic hX (1/2) (1/2) 0
  simp only [zero_mul, add_zero] at h
  have e : ∀ i j, z X i j ^ 1 = 1/2 + (1/2) * inner ℝ (X i) (X j) := fun i j => by unfold z; ring
  rw [delta, zSum_Q]
  simp only [zSum, e, h]
  ring

theorem moment_two {X : Cloud} (hX : UnitCloud X) :
    delta X (fun v => v^2) = centroidSq X/4 + frameDefect X/8 := by
  have h := sum_quadratic hX (1/4) (1/2) (1/4)
  have e : ∀ i j, z X i j ^ 2 = 1/4 + (1/2) * inner ℝ (X i) (X j) +
      (1/4) * (inner ℝ (X i) (X j))^2 := fun i j => by unfold z; ring
  rw [delta, zSum_Q]
  simp only [zSum, e, h]
  nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]

theorem moments_one_to_six (cw : CohnWoo) {X : Cloud} (hX : UnitCloud X)
    (k : ℕ) (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) : 0 ≤ delta X (fun v => v^k) := by
  obtain rfl | rfl | hk : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · rw [moment_one hX]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  · rw [moment_two hX]
    exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (div_nonneg (Riesz10S3.frameDefect_nonneg X) (by norm_num))
  · exact cw X hX k hk hk₆

private theorem cheb_bound {X : Cloud} (hX : UnitCloud X) (g : ℝ → ℝ) (m : ℝ)
    (hm : 0 < m) (hg : g 1 = m) (hp : 0 ≤ ∑ i, ∑ j, g (inner ℝ (X i) (X j))) :
    0 ≤ zSum X (fun v => g (2*v-1)/m + 1/9) := by
  have hdiag (i) : inner ℝ (X i) (X i) = 1 := by rw [real_inner_self_eq_norm_sq, hX i]; norm_num
  have h := Riesz10S3.sum_ordered_sym (fun i j => g (inner ℝ (X i) (X j)))
    (fun i j => congrArg g (real_inner_comm _ _))
  simp only [hdiag, hg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hz (i j) : 2*z X i j-1 = inner ℝ (X i) (X j) := by unfold z; ring
  have hc := pairSum_constant (1/9)
  unfold pairSum at hc
  simp only [zSum, pairSum, hz, sum_add_distrib]
  rw [hc]
  simp only [← sum_div]
  have hs : -5*m ≤ ∑ i, ∑ j ∈ Ioi i, g (inner ℝ (X i) (X j)) := by linarith only [hp, h]
  linarith only [(le_div_iff₀ hm).2 (show -5*m ≤ _ from hs)]

theorem cheb1_nonneg {X : Cloud} (hX : UnitCloud X) :
    0 ≤ zSum X (fun v => (2*v-1) + 1/9) := by
  convert cheb_bound hX (fun t => 2*t) 2 (by norm_num) (by norm_num) (CAP.LP.M1_nonneg X) using 1
  ring_nf

theorem cheb2_nonneg {X : Cloud} (hX : UnitCloud X) :
    0 ≤ zSum X (fun v => (4*(2*v-1)^2-1)/3 + 1/9) :=
  cheb_bound hX (fun t => 4*t^2-1) 3 (by norm_num) (by norm_num) (CAP.LP.M2_nonneg X hX)

theorem cheb3_nonneg {X : Cloud} (hX : UnitCloud X) :
    0 ≤ zSum X (fun v => (2*(2*v-1)^3-(2*v-1)) + 1/9) := by
  convert cheb_bound hX (fun t => 8*t^3-4*t) 4 (by norm_num) (by norm_num)
    (CAP.LP.M3_nonneg X hX) using 1
  ring_nf

end Subharmonic
