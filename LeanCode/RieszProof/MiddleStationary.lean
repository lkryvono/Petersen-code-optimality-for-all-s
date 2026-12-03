import RieszProof.MiddleSecant
import RieszProof.MiddleCoefficients
import RieszProof.ConformalBounds
import RieszProof.MiddleShell

noncomputable section
namespace Riesz10S3.Middle
open Finset Moments S3N10.CellP

private theorem rational_rpow_upper {x b y : ℝ} (a n : ℕ) (hn : n ≠ 0)
    (hx : 1 ≤ x) (hb : 0 ≤ b) (hy : y ≤ (a:ℝ)/n) (h : x^a ≤ b^n) : x^y ≤ b := by
  have hxn := Real.rpow_le_rpow_of_exponent_le hx hy
  apply hxn.trans (le_of_pow_le_pow_left₀ hn hb ?_)
  rw [← Real.rpow_mul_natCast (le_trans zero_le_one hx), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn),
    Real.rpow_natCast]
  exact h

theorem collar_secant_constants {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.005) :
    12.4 ≤ stationarityGamma y ∧ stationarityM y ≤ 1.03 := by
  have hd := secantDen_pos hy
  have he := rational_rpow_upper (y := y) (x := 2) (b := 1.005) 1 200 (by decide) (by norm_num)
    (by norm_num) (by norm_num <;> linarith only [hu]) (by norm_num)
  have hb := rational_rpow_upper (y := y) (x := 500/129) (b := 1.01) 1 200 (by decide) (by norm_num)
    (by norm_num) (by norm_num <;> linarith only [hu]) (by norm_num)
  have hlo : 1 ≤ secantDen y := by unfold secantDen; linarith only [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hy]
  have hhi : secantDen y ≤ 1.01 := by unfold secantDen; linarith only [he]
  constructor
  · unfold stationarityGamma
    linarith only [(le_div_iff₀ hd).mpr (show 7.4 * secantDen y ≤ 7.5 by linarith only [hhi])]
  · have hrat : (1+y)*(2+y)/(2*secantDen y) ≤ 1.01 := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith only [hlo, hy, hu, mul_nonneg (sub_nonneg.mpr hu) hy])
    unfold stationarityM
    exact (mul_le_mul hrat hb (by positivity) (by norm_num)).trans (by norm_num)

theorem lower_secant_constants {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.18) :
    10.9 ≤ stationarityGamma y ∧ stationarityM y ≤ 1.33 := by
  have hd := secantDen_pos hy
  have he := rational_rpow_upper (y := y) (x := 2) (b := 1.135) 9 50 (by decide) (by norm_num)
    (by norm_num) (by norm_num <;> linarith only [hu]) (by norm_num)
  have hb := rational_rpow_upper (y := y) (x := 500/129) (b := 1.28) 9 50 (by decide) (by norm_num)
    (by norm_num) (by norm_num <;> linarith only [hu]) (by norm_num)
  have hlo : 1 + 1.386*y ≤ secantDen y := by
    unfold secantDen
    have h := Real.add_one_le_exp (Real.log 2 * y)
    rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h
    nlinarith only [h, mul_nonneg (show 0 ≤ Real.log 2 - 0.693 by linarith only [Real.log_two_gt_d9]) hy]
  have hhi : secantDen y ≤ 1.27 := by unfold secantDen; linarith only [he]
  constructor
  · unfold stationarityGamma
    linarith only [(le_div_iff₀ hd).mpr (show 5.9 * secantDen y ≤ 7.5 by linarith only [hhi])]
  · have hrat : (1+y)*(2+y)/(2*secantDen y) ≤ 1.037 := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith only [hlo, hy, hu, mul_nonneg (sub_nonneg.mpr hu) hy])
    unfold stationarityM
    exact (mul_le_mul hrat hb (by positivity) (by norm_num)).trans (by norm_num)


/-- The force of a minimizer at its actual exponent: the affine part of the
normalized secant yields (gamma+mu) rho, with the signed sum as its residual. -/
theorem stationary_secant_identity {y : ℝ} (hy : 0 ≤ y) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    {e : Point} (he : ‖e‖ = 1) {ρ : ℝ} (hcent : ∑ i, X i = ρ • e) :
    (stationarityGamma y + directionalVariance e X)*ρ =
      -∑ i : Fin 10, ∑ j ∈ Ioi i, powerSecant y (inner ℝ (X i) (X j)) *
        (inner ℝ e (X i) + inner ℝ e (X j)) := by
  let z (i : Fin 10) := inner ℝ e (X i)
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  have hs : ∑ i, z i = ρ := by
    simp only [z, ← inner_sum, hcent, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hrow (i) : ∑ j, t i j = ρ*z i := by
    simp only [t,z,← inner_sum, hcent, real_inner_smul_right, real_inner_comm (X i) e]
  have hdiag (i) : t i i = 1 := by simp [t, hX.1]
  have hconst : (∑ i, ∑ j ∈ Ioi i, (z i + z j)) = 9*ρ := by
    have h := paired_endpoints (fun _ _ => 1) z fun _ _ => rfl
    simp [← mul_sum, hs] at h
    linarith
  have hdot : (∑ i, ∑ j ∈ Ioi i, t i j*(z i + z j)) = ρ*directionalVariance e X - ρ := by
    have h := paired_endpoints t z (fun i j => real_inner_comm _ _)
    simp only [hrow, hdiag, one_mul, hs, mul_assoc, ← mul_sum] at h
    simpa [directionalVariance, z, sq] using h
  have h := congrArg (inner ℝ e) (minimizer_power_force_zero (by linarith : 0 < 1+y) hX hmin)
  simp only [inner_sum, real_inner_smul_right, inner_add_right, inner_zero_right] at h
  have hsum : ∑ i, ∑ j ∈ Ioi i, (1-t i j)^(-(1+y)) * (z i + z j) = 0 := h
  have res (i j : Fin 10) : powerSecant y (t i j) * (z i + z j) =
      secantScale y * ((1-t i j)^(-(1+y)) * (z i + z j)) -
      secantConstant y * (z i + z j) - t i j*(z i + z j) := by unfold powerSecant; ring
  have hgamma : 9*secantConstant y - 1 = stationarityGamma y := by
    unfold secantConstant stationarityGamma
    ring
  change _ = -∑ i, ∑ j ∈ Ioi i, powerSecant y (t i j) * (z i + z j)
  simp only [res, sum_sub_distrib, ← mul_sum, hsum, hconst, hdot, mul_zero]
  nlinarith only [congrArg (· * ρ) hgamma]

/-- Directional Cauchy--Schwarz in the actual-exponent stationarity identity, with C=rho². -/
theorem stationary_directional_bound {y : ℝ} (hy : 0 ≤ y) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y)
    (hs : S3N10.Separated X) {e : Point} (he : ‖e‖ = 1) {ρ : ℝ}
    (hcent : ∑ i, X i = ρ • e) :
    ρ ^ 2 * (stationarityGamma y + directionalVariance e X)^2 ≤
      2.75 * (stationarityM y)^2 * (8*directionalVariance e X + ρ^2) * harmonicJ X := by
  let r (q : EdgeIndex) := powerSecant y (inner ℝ (X q.1) (X q.2))
  let z (i : Fin 10) := inner ℝ e (X i)
  let μ := directionalVariance e X
  have cap (i j : Fin 10) (hij : i < j) : inner ℝ (X i) (X j) ≤ 0.57 := by linarith only [hs i j hij.ne]
  have sqbound : ∑ q ∈ edges, r q ^ 2 ≤ (stationarityM y)^2 *
      ∑ q ∈ edges, (secantRemainder (inner ℝ (X q.1) (X q.2)))^2 := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨i,j⟩ := q
    have hij : i < j := mem_Ioi.mp (mem_sigma.mp hq).2
    have hh := power_secant_bound hy (cap i j hij)
    have hh2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa only [r, secantRemainder, mul_pow, sq_abs] using hh2
  have ha := sqbound.trans (mul_le_mul_of_nonneg_left (secant_square_sum_bound cap) (sq_nonneg _))
  have hsumz : ∑ i, z i = ρ := by
    simp only [z, ← inner_sum, hcent, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hv : (∑ q ∈ edges, (z q.1 + z q.2)^2) = 8*μ+ρ^2 := by
    simpa only [edges, sum_sigma, pairSum, filter_lt_eq_Ioi, hsumz, μ, directionalVariance, z] using direction_sum z
  have his := stationary_secant_identity hy hX hmin he hcent
  have hi : (stationarityGamma y + μ) * ρ = -∑ q ∈ edges, r q * (z q.1 + z q.2) := by
    simpa only [edges, r, z, μ, sum_sigma] using his
  have hcs := sum_mul_sq_le_sq_mul_sq edges r (fun q => z q.1 + z q.2)
  rw [hv] at hcs
  have hnon : 0 ≤ 8*μ+ρ^2 := by dsimp [μ,directionalVariance]; positivity
  have hcost := hcs.trans (mul_le_mul_of_nonneg_right ha hnon)
  have hsq := congrArg (· ^ 2) hi
  rw [neg_sq, mul_pow] at hsq
  change ρ^2 * (stationarityGamma y + μ)^2 ≤ 2.75 * (stationarityM y)^2 * (8*μ+ρ^2) * harmonicJ X
  nlinarith only [hsq, hcost]

end Riesz10S3.Middle