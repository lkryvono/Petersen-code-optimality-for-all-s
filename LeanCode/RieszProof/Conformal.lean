import RieszProof.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

noncomputable section
namespace Riesz10S3
open Real Finset Filter
open scoped Topology

/-- Spatial numerator of the Lorentz boost in the unit direction `e`. -/
private def boostNumerator (b : ℝ) (e x : Point) : Point :=
  √(1-b^2) • x + ((1-√(1-b^2)) * inner ℝ e x + b) • e

def boostPoint (b : ℝ) (e x : Point) : Point :=
  ((1 + b * inner ℝ e x)⁻¹) • boostNumerator b e x

private theorem boost_denom_pos {b : ℝ} (hb : |b| < 1) {e x : Point}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) : 0 < 1 + b * inner ℝ e x := by
  have h := abs_real_inner_le_norm e x
  rw [he, hx, mul_one] at h
  have hb' : |b * inner ℝ e x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans_lt hb
  linarith [neg_abs_le (b * inner ℝ e x)]

theorem boost_one_sub_sq_pos {b : ℝ} (hb : |b| < 1) : 0 < 1-b^2 := by
  have h₁ : 0 < 1-b := sub_pos.mpr ((le_abs_self b).trans_lt hb)
  have h₂ : 0 < 1+b := by linarith [(abs_lt.mp hb).1]
  nlinarith [mul_pos h₁ h₂]

private theorem boost_gap {b : ℝ} (hb : |b| < 1) {e : Point} (he : ‖e‖ = 1) (x y : Point) :
    (1 + b * inner ℝ e x) * (1 + b * inner ℝ e y) -
      inner ℝ (boostNumerator b e x) (boostNumerator b e y) =
    (1-b^2) * (1 - inner ℝ x y) := by
  have hee : inner ℝ e e = 1 := by simp [he]
  have hs : (√(1-b^2))^2 = 1-b^2 := Real.sq_sqrt (boost_one_sub_sq_pos hb).le
  have hxe : inner ℝ x e = inner ℝ e x := real_inner_comm _ _
  simp only [boostNumerator, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hee, hxe]
  linear_combination (inner ℝ e x * inner ℝ e y - inner ℝ x y) * hs

private theorem boost_inner_gap {b : ℝ} (hb : |b| < 1) {e x y : Point}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 + b * inner ℝ e x) * (1 + b * inner ℝ e y) *
      (1 - inner ℝ (boostPoint b e x) (boostPoint b e y)) =
      (1-b^2) * (1 - inner ℝ x y) := calc
  _ = (1 + b * inner ℝ e x) * (1 + b * inner ℝ e y) -
      inner ℝ (boostNumerator b e x) (boostNumerator b e y) := by
    simp only [boostPoint, real_inner_smul_left, real_inner_smul_right]
    field_simp [(boost_denom_pos hb he hx).ne', (boost_denom_pos hb he hy).ne']
  _ = _ := boost_gap hb he x y

theorem boost_unit {b : ℝ} (hb : |b| < 1) {e x : Point}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) : ‖boostPoint b e x‖ = 1 := by
  have h := boost_inner_gap hb he hx hx
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, one_pow, sub_self, mul_zero] at h
  have hd := boost_denom_pos hb he hx
  have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hd.ne' hd.ne')
  nlinarith [norm_nonneg (boostPoint b e x)]

theorem boost_dist_sq {b : ℝ} (hb : |b| < 1) {e x y : Point}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 + b * inner ℝ e x) * (1 + b * inner ℝ e y) *
      dist (boostPoint b e x) (boostPoint b e y) ^ 2 =
      (1-b^2) * dist x y ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, boost_unit hb he hx, boost_unit hb he hy, hx, hy,
    one_pow]
  linear_combination 2 * boost_inner_gap hb he hx hy

theorem boost_configuration {b : ℝ} (hb : |b| < 1) {e : Point} (he : ‖e‖ = 1)
    {X : Cloud} (hX : IsConfiguration X) : IsConfiguration (fun i => boostPoint b e (X i)) := by
  refine ⟨fun i => boost_unit hb he (hX.1 i), fun i j hij => hX.2 (dist_eq_zero.mp ?_)⟩
  have h := boost_dist_sq hb he (hX.1 i) (hX.1 j)
  change boostPoint b e (X i) = boostPoint b e (X j) at hij
  rw [hij, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  have hd := (mul_eq_zero.mp h.symm).resolve_left (boost_one_sub_sq_pos hb).ne'
  exact mul_self_eq_zero.mp (by simpa only [sq] using hd)

def boostFactor (a c b : ℝ) : ℝ := (1 + b*a)*(1 + b*c)/(1-b^2)

def directionalEnergy (p : ℝ) (e : Point) (X : Cloud) (b : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, dist (X i) (X j) ^ (-(2*p)) *
    (boostFactor (inner ℝ e (X i)) (inner ℝ e (X j)) b)^p

private theorem boost_pair_energy {b : ℝ} (hb : |b| < 1) {e x y : Point}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (p : ℝ) :
    dist (boostPoint b e x) (boostPoint b e y) ^ (-(2*p)) =
    dist x y ^ (-(2*p)) * (boostFactor (inner ℝ e x) (inner ℝ e y) b)^p := by
  let k := boostFactor (inner ℝ e x) (inner ℝ e y) b
  have hk : 0 < k := div_pos (mul_pos (boost_denom_pos hb he hx) (boost_denom_pos hb he hy))
    (boost_one_sub_sq_pos hb)
  have hd : dist (boostPoint b e x) (boostPoint b e y) ^ 2 = dist x y ^ 2 / k := by
    apply (eq_div_iff hk.ne').mpr
    change _ * (_ / _) = _
    rw [← mul_div_assoc, div_eq_iff (boost_one_sub_sq_pos hb).ne']
    linarith only [boost_dist_sq hb he hx hy]
  have hr (v : ℝ) (hv : 0 ≤ v) : v ^ (-(2*p)) = (v^2)^(-p) := by
    rw [← Real.rpow_natCast_mul hv]; congr 1; ring
  rw [hr _ dist_nonneg, hr _ dist_nonneg, hd, Real.div_rpow (sq_nonneg _) hk.le,
    Real.rpow_neg hk.le, div_inv_eq_mul]
  
theorem boost_energy {b : ℝ} (hb : |b| < 1) {e : Point} (he : ‖e‖ = 1)
    {X : Cloud} (hX : IsConfiguration X) (p : ℝ) :
    energy (2*p) (fun i => boostPoint b e (X i)) = directionalEnergy p e X b :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => boost_pair_energy hb he (hX.1 i) (hX.1 j) p

@[simp] theorem directionalEnergy_zero (p : ℝ) (e : Point) (X : Cloud) :
    directionalEnergy p e X 0 = energy (2*p) X := by simp [directionalEnergy, boostFactor, energy]

private theorem hasDerivAt_boostFactor (a c : ℝ) : HasDerivAt (boostFactor a c) (a+c) 0 := by
  have lin (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + t*u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const u).const_add 1
  have den : HasDerivAt (fun t : ℝ => 1-t^2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).const_sub 1
  change HasDerivAt (fun t : ℝ => (1+t*a)*(1+t*c)/(1-t^2)) (a+c) 0
  simpa only [Pi.div_def, Pi.mul_def, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    one_mul, mul_one, mul_zero, div_one, one_pow] using
    ((lin a).mul (lin c)).div den (by norm_num : 1-(0:ℝ)^2 ≠ 0)

def directionalForce (p : ℝ) (e : Point) (X : Cloud) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, dist (X i) (X j) ^ (-(2*p)) *
    (inner ℝ e (X i) + inner ℝ e (X j))

theorem hasDerivAt_directionalEnergy (p : ℝ) (e : Point) (X : Cloud) :
    HasDerivAt (directionalEnergy p e X) (p * directionalForce p e X) 0 := by
  unfold directionalEnergy directionalForce
  simp only [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  let a := inner ℝ e (X i)
  let c := inner ℝ e (X j)
  have h := (hasDerivAt_boostFactor a c).rpow_const (p := p)
    (Or.inl (by norm_num [boostFactor] : boostFactor a c 0 ≠ 0))
  simpa [boostFactor, a, c, mul_assoc, mul_left_comm, mul_comm] using
    h.const_mul (dist (X i) (X j) ^ (-(2*p)))

theorem minimizer_directionalForce_zero {p : ℝ} (hp : 0 < p)
    {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*p) X ≤ energy (2*p) Y)
    {e : Point} (he : ‖e‖ = 1) : directionalForce p e X = 0 := by
  have hlocal : IsLocalMin (directionalEnergy p e X) 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with b hb
    rw [directionalEnergy_zero, ← boost_energy (abs_lt.mpr hb) he hX p]
    exact hmin _ (boost_configuration (abs_lt.mpr hb) he hX)
  exact (mul_eq_zero.mp ((hasDerivAt_directionalEnergy p e X).deriv.symm.trans
    hlocal.deriv_eq_zero)).resolve_left hp.ne'

theorem minimizer_force_zero {p : ℝ} (hp : 0 < p) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*p) X ≤ energy (2*p) Y) :
    ∑ i, ∑ j ∈ Ioi i, (dist (X i) (X j) ^ (-(2*p))) • (X i + X j) = 0 := by
  apply WithLp.ofLp_injective 2
  funext k
  let e : Point := EuclideanSpace.single k 1
  have h := minimizer_directionalForce_zero hp hX hmin (e := e) (by simp [e])
  have hinner : inner ℝ e (∑ i, ∑ j ∈ Ioi i,
      (dist (X i) (X j) ^ (-(2*p))) • (X i + X j)) = 0 := by
    simpa only [directionalForce, inner_sum, real_inner_smul_right, inner_add_right] using h
  simpa [e, EuclideanSpace.inner_single_left] using hinner

theorem dist_weight_inner {X : Cloud} (hX : IsConfiguration X) (p : ℝ) (i j : Fin 10) :
    dist (X i) (X j) ^ (-(2*p)) = (2:ℝ)^(-p) * (1-inner ℝ (X i) (X j))^(-p) := by
  have hbound := real_inner_le_norm (X i) (X j)
  rw [hX.1 i, hX.1 j, mul_one] at hbound
  have hd : dist (X i) (X j)^2 = 2*(1-inner ℝ (X i) (X j)) := by
    rw [dist_eq_norm, norm_sub_sq_real, hX.1 i, hX.1 j]; ring
  calc
    _ = (dist (X i) (X j)^2)^(-p) := by
      rw [← Real.rpow_natCast_mul dist_nonneg]; congr 1; ring
    _ = _ := by rw [hd, Real.mul_rpow (by norm_num) (sub_nonneg.mpr hbound)]

/-- The vector stationarity identity from the conformal first variation in Section 3. -/
theorem minimizer_power_force_zero {p : ℝ} (hp : 0 < p) {X : Cloud} (hX : IsConfiguration X)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*p) X ≤ energy (2*p) Y) :
    ∑ i, ∑ j ∈ Ioi i, ((1-inner ℝ (X i) (X j))^(-p)) • (X i + X j) = 0 := by
  have h := minimizer_force_zero hp hX hmin
  simp only [dist_weight_inner hX, ← smul_smul, ← Finset.smul_sum] at h
  exact (smul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).ne'

def boostCross (e : Point) (X : Cloud) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, dist (X i) (X j) ^ (-2:ℝ) * inner ℝ e (X i) * inner ℝ e (X j)

theorem harmonic_boost_expansion {b : ℝ} (hb : |b| < 1) (e : Point) (X : Cloud) :
    (1-b^2) * directionalEnergy 1 e X b =
      energy 2 X + b * directionalForce 1 e X + b^2 * boostCross e X := by
  unfold directionalEnergy energy directionalForce boostCross
  simp only [mul_sum, ← sum_add_distrib, mul_one, Real.rpow_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold boostFactor
  field_simp [(boost_one_sub_sq_pos hb).ne']
  ring

end Riesz10S3

