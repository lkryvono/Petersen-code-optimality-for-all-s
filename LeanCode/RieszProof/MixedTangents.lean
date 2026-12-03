import RieszProof.HermiteSix
import RieszProof.Moments
import Mathlib.Tactic.ComputeDegree

/-! Supporting tangents to the mixed Hermite divided difference. -/
noncomputable section
namespace Riesz10S3.MixedTangents
open Set Polynomial Real Moments

private structure PolePoly where
  c : ℝ
  z : ℝ
  poly : ℝ[X]

private def PolePoly.val (J : PolePoly) (x : ℝ) : ℝ :=
  J.c * (6-x)^J.z - J.poly.eval x

private def PolePoly.next (J : PolePoly) : PolePoly :=
  ⟨-J.c*J.z, J.z-1, J.poly.derivative⟩

private theorem PolePoly.step (J : PolePoly) : HermiteSix.D J.val J.next.val := by
  intro x hx
  have hg := (((hasDerivAt_const x (6 : ℝ)).sub (hasDerivAt_id x)).rpow_const
    (p := J.z) (Or.inl (show 6-x ≠ 0 by linarith))).const_mul J.c
  apply (hg.sub (J.poly.hasDerivAt x)).congr_deriv
  dsimp [PolePoly.val, PolePoly.next]
  ring

private theorem PolePoly.iterate_poly (J : PolePoly) (n : ℕ) :
    ((PolePoly.next^[n]) J).poly = (Polynomial.derivative^[n]) J.poly := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply']; exact congrArg Polynomial.derivative ih

private theorem PolePoly.iterate_sign (J : PolePoly) (hc : 0 < J.c) (hz : J.z < 0) (n : ℕ) :
    0 < ((PolePoly.next^[n]) J).c ∧ ((PolePoly.next^[n]) J).z < 0 := by
  induction n with
  | zero => exact ⟨hc, hz⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply', PolePoly.next]
    exact ⟨mul_pos_of_neg_of_neg (neg_lt_zero.mpr ih.1) ih.2, by linarith only [ih.2]⟩

private theorem PolePoly.nonneg (J : PolePoly) (hC : 0 < J.c) (hZ : J.z < 0)
    (hdeg : J.poly.natDegree ≤ 5) {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc : c < 6)
    (hcontact : ∀ u ∈ ({a,b,c} : Set ℝ), J.val u = 0 ∧ J.next.val u = 0) {x : ℝ} (hx : x < 6) :
    0 ≤ J.val x := by
  let F (i : Fin 7) := ((PolePoly.next^[i.val]) J).val
  have d (i : Fin 6) : HermiteSix.D (F i.castSucc) (F i.succ) := by
    simpa only [F, Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply'] using
      ((PolePoly.next^[i.val]) J).step
  have hpos (v : ℝ) (hv : v < 6) : 0 < F 6 v := by
    change 0 < ((PolePoly.next^[6]) J).c * (6-v)^((PolePoly.next^[6]) J).z -
      ((PolePoly.next^[6]) J).poly.eval v
    rw [J.iterate_poly, Polynomial.iterate_derivative_eq_zero (by omega : J.poly.natDegree < 6)]
    simpa using mul_pos (J.iterate_sign hC hZ 6).1 (rpow_pos_of_pos (sub_pos.mpr hv) _)
  exact HermiteSix.nonneg_of_three_contacts F d hpos hab hbc hc hcontact hx

private def variablePoly : ℝ[X] := C (2/5 : ℝ)*(X-1)
private def basePoly (p : ℝ) : ℝ[X] := (C 6-X)*
  (1+C ((p-Moments.D p)/2)*variablePoly-C (U p)*variablePoly^2-C (Moments.D p)) + C (5*Moments.D p)
private def nodesPoly : ℝ[X] := (X-1)^2*(X-C (7/2))^2
private def baseJet (p : ℝ) : PolePoly := ⟨5^p, 1-p, basePoly p⟩
private def slopeL (x : ℝ) := 2*(x-1)*(x-7/2)^2 + 2*(x-1)^2*(x-7/2)
private def candidate (p y a b : ℝ) : PolePoly := ⟨5^p, 1-p,
  basePoly p + nodesPoly * (C a + C b * (X-C y))⟩

private theorem candidate_degree (p y a b : ℝ) : (candidate p y a b).poly.natDegree ≤ 5 := by
  unfold candidate basePoly nodesPoly variablePoly
  dsimp only
  compute_degree

private theorem nodes_value (x : ℝ) : nodesPoly.eval x = L x := by simp [nodesPoly,L]
private theorem nodes_slope (x : ℝ) : nodesPoly.derivative.eval x = slopeL x := by
  simp [nodesPoly, slopeL, derivative_mul, derivative_sub, derivative_pow]; ring

private theorem candidate_value (p y a b x : ℝ) : (candidate p y a b).val x =
    (baseJet p).val x - L x*(a+b*(x-y)) := by
  simp [candidate, PolePoly.val, baseJet, nodes_value]; ring

private theorem candidate_slope (p y a b x : ℝ) : (candidate p y a b).next.val x =
    (baseJet p).next.val x - slopeL x*(a+b*(x-y)) - L x*b := by
  simp [candidate, PolePoly.val, PolePoly.next, baseJet, derivative_add, derivative_mul, derivative_sub,
    nodes_value, nodes_slope]; ring

private theorem kernel_power (p x : ℝ) (hx : x < 6) :
    (5:ℝ)^p * (6-x)^(-p) = f p x := by
  rw [f, div_rpow (by norm_num) (by linarith), rpow_neg (by linarith), div_eq_mul_inv]

private theorem numerator_value (p x : ℝ) (hx : x < 6) :
    (baseJet p).val x = (6-x)*(f p x-interp p x) := by
  have h : (6-x)^(1-p) = (6-x)*(6-x)^(-p) := by
    rw [sub_eq_add_neg 1 p, rpow_add (by linarith : 0 < 6-x), rpow_one]
  simp only [baseJet, PolePoly.val, basePoly, variablePoly, eval_add, eval_sub, eval_C, eval_X,
    eval_one, eval_mul, eval_pow, h]
  rw [← kernel_power p x hx]
  unfold interp v
  field_simp [show 6-x ≠ 0 by linarith]
  ring

private theorem numerator_slope (p x : ℝ) (hx : x < 6) :
    (baseJet p).next.val x = (p-1)*f p x - (basePoly p).derivative.eval x := by
  unfold baseJet PolePoly.next PolePoly.val
  dsimp only
  rw [show 1-p-1 = -p by ring, ← kernel_power p x hx]
  ring

private theorem contacts (p : ℝ) (y a b : ℝ) (x : ℝ) (hx : x=1 ∨ x=7/2) :
    (candidate p y a b).val x = 0 ∧ (candidate p y a b).next.val x = 0 := by
  rcases hx with h | h <;> subst x <;> rw [candidate_value, candidate_slope, numerator_value _ _ (by norm_num),
    numerator_slope _ _ (by norm_num)] <;>
    norm_num [f, interp, v, L, slopeL, Moments.D, U, basePoly, variablePoly, derivative_add, derivative_mul,
      derivative_sub, derivative_pow] <;> (try constructor) <;> ring

/-- Slope of the mixed divided difference at a noncontact point. -/
def tangentSlope (p y : ℝ) : ℝ :=
  ((p-1)*f p y - (basePoly p).derivative.eval y - slopeL y * K p y) / L y

private theorem positiveL {y : ℝ} (h1 : y ≠ 1) (hr : y ≠ 7/2) : 0 < L y :=
  mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))

/-- The supporting-line inequality for two noncontact points. This includes
the left endpoint x = 0 of the physical range. -/
theorem support {p x y : ℝ} (hp : 1 < p) (hx : x < 6) (hy : y < 6)
    (hx1 : x ≠ 1) (hxr : x ≠ 7/2) (hy1 : y ≠ 1) (hyr : y ≠ 7/2) :
    K p y + tangentSlope p y*(x-y) ≤ K p x := by
  let J := candidate p y (K p y) (tangentSlope p y)
  have hLy := (positiveL hy1 hyr).ne'
  have hval : J.val y = 0 ∧ J.next.val y = 0 := by
    rw [show J = candidate p y (K p y) (tangentSlope p y) from rfl, candidate_value, candidate_slope,
      numerator_value _ _ hy, numerator_slope _ _ hy]
    constructor
    · unfold K; field_simp [hLy]; ring
    · unfold tangentSlope; field_simp [hLy]; ring
  have h13 (u : ℝ) (h : u = 1 ∨ u = 7/2) : J.val u = 0 ∧ J.next.val u = 0 :=
    contacts p y _ _ u h
  have hc : 0 < J.c := rpow_pos_of_pos (by norm_num) p
  have hz : J.z < 0 := by change 1-p < 0; linarith
  have hd : J.poly.natDegree ≤ 5 := candidate_degree _ _ _ _
  have hnonneg : 0 ≤ J.val x := by
    rcases lt_or_gt_of_ne hy1 with h | h
    · apply J.nonneg hc hz hd h (show (1:ℝ)<7/2 by norm_num) (by norm_num) _ hx
      intro u hu
      rcases (by simpa using hu : u=y ∨ u=1 ∨ u=7/2) with e | e
      · simpa [e] using hval
      · exact h13 u e
    · rcases lt_or_gt_of_ne hyr with hr | hr
      · apply J.nonneg hc hz hd h hr (by norm_num) _ hx
        intro u hu
        rcases (by simpa using hu : u=1 ∨ u=y ∨ u=7/2) with e | e | e
        · exact h13 u (Or.inl e)
        · simpa [e] using hval
        · exact h13 u (Or.inr e)
      · apply J.nonneg hc hz hd (show (1:ℝ)<7/2 by norm_num) hr hy _ hx
        intro u hu
        rcases (by simpa using hu : u=1 ∨ u=7/2 ∨ u=y) with e | e | e
        · exact h13 u (Or.inl e)
        · exact h13 u (Or.inr e)
        · simpa [e] using hval
  change 0 ≤ (candidate p y (K p y) (tangentSlope p y)).val x at hnonneg
  rw [candidate_value, numerator_value _ _ hx] at hnonneg
  exact (le_div_iff₀ (positiveL hx1 hxr)).2 (by linarith only [hnonneg, mul_comm (L x) (K p y + tangentSlope p y*(x-y))])

theorem at_zero (p : ℝ) : K p 0 = 24/49*((5/6:ℝ)^p-1+p/5-Moments.D p/30+4*U p/25) := by
  norm_num [K, L, f, interp, v]
  ring

theorem slope_zero (p : ℝ) : tangentSlope p 0 =
    24/49*(p*(5/6:ℝ)^p/6-p/5+11*Moments.D p/180-8*U p/25)+101/42*K p 0 := by
  norm_num [tangentSlope, L, slopeL, f, basePoly, variablePoly, derivative_add, derivative_mul,
    derivative_sub, derivative_pow, at_zero]
  ring

private theorem poly_increment {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : B x - B y ≤ 53*(x-y) := by
  have hx := hy.trans hxy
  have h : 52.5 + 0.25*(x+y) - 3*(x^2+x*y+y^2) - (x^3+x^2*y+x*y^2+y^3) ≤ 53 := by
    nlinarith only [sq_nonneg (x-1/24), sq_nonneg (y-1/24), mul_nonneg hx hy,
      pow_nonneg hx 3, pow_nonneg hy 3, mul_nonneg (sq_nonneg x) hy, mul_nonneg hx (sq_nonneg y)]
  unfold B
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)]

/-- Monotone increments of K minus the seventh-power polynomial, including
intervals that pass across either removable contact. The slope at zero
controls every nonnegative continuation. -/
theorem price_increment {p x y : ℝ} (hp : 1 < p) (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x < 6)
    (hy1 : y ≠ 1) (hyr : y ≠ 7/2) (hx1 : x ≠ 1) (hxr : x ≠ 7/2) :
    (tangentSlope p 0 - 53*lam p)*(x-y) ≤
      (K p x - lam p*B x) - (K p y - lam p*B y) := by
  have hy6 := hxy.trans_lt hx
  have sl : tangentSlope p 0 ≤ tangentSlope p y := by
    rcases eq_or_lt_of_le hy with hy0 | hypos
    · rw [←hy0]
    · have h₁ := support hp hy6 (by norm_num : (0:ℝ)<6) hy1 hyr (by norm_num) (by norm_num)
      have h₂ := support hp (by norm_num : (0:ℝ)<6) hy6 (by norm_num) (by norm_num) hy1 hyr
      exact le_of_mul_le_mul_right (by linarith only [h₁,h₂] :
        tangentSlope p 0*y ≤ tangentSlope p y*y) hypos
  nlinarith only [support hp hx hy6 hx1 hxr hy1 hyr,
    mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left (poly_increment hy hxy) (lambda_pos hp).le]

end Riesz10S3.MixedTangents
