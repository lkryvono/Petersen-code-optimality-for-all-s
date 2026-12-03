import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

noncomputable section
namespace Riesz10S3.Hermite
open Set

/-- A derivative specified at every point to the left of the pole at 1. -/
def Derivative (f g : ℝ → ℝ) : Prop := ∀ x < 1, HasDerivAt f (g x) x

private theorem between {f g : ℝ → ℝ} (h : Derivative f g) {a b : ℝ}
    (hab : a < b) (hb : b < 1) (ha0 : f a = 0) (hb0 : f b = 0) :
    ∃ c, a < c ∧ c < b ∧ g c = 0 :=
  let ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx => (h x (hx.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (ha0.trans hb0.symm) (fun x hx => h x (hx.2.trans hb))
  ⟨c, hc.1, hc.2, h0⟩

private theorem fourth_zero_above {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Derivative f₁ f₂) (h₂ : Derivative f₂ f₃) (h₃ : Derivative f₃ f₄)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (za : f₁ a = 0) (zb : f₁ b = 0) (zc : f₁ c = 0) (zd : f₁ d = 0) :
    ∃ t, a < t ∧ t < 1 ∧ f₄ t = 0 :=
  let ⟨u, au, ub, zu⟩ := between h₁ hab ((hbc.trans hcd).trans hd) za zb
  let ⟨_, bv, vc, zv⟩ := between h₁ hbc (hcd.trans hd) zb zc
  let ⟨_, cw, wd, zw⟩ := between h₁ hcd hd zc zd
  let ⟨m, um, mv, zm⟩ := between h₂ (ub.trans bv) ((vc.trans hcd).trans hd) zu zv
  let ⟨_, vn, nw, zn⟩ := between h₂ (vc.trans cw) (wd.trans hd) zv zw
  let ⟨t, mt, tn, zt⟩ := between h₃ (mv.trans vn) ((nw.trans wd).trans hd) zm zn
  ⟨t, (au.trans um).trans mt, ((tn.trans nw).trans wd).trans hd, zt⟩

/-- Two double contact zeros and a third distinct zero force a zero of the fourth derivative. -/
theorem double_contact_rolle_above {lo : ℝ} (hlo : lo ≤ -1) {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (h : Derivative f f₁)
    (h₁ : Derivative f₁ f₂) (h₂ : Derivative f₂ f₃) (h₃ : Derivative f₃ f₄)
    (a : f (-1) = 0) (b : f 0 = 0) (a₁ : f₁ (-1) = 0) (b₁ : f₁ 0 = 0)
    {x : ℝ} (hx : x < 1) (hx₁ : x ≠ -1) (hx₀ : x ≠ 0) (zx : f x = 0) (hlx : lo ≤ x) :
    ∃ t, lo ≤ t ∧ t < 1 ∧ f₄ t = 0 := by
  obtain ⟨u, hu₁, hu₀, zu⟩ := between h (by norm_num : (-1:ℝ) < 0) (by norm_num) a b
  rcases lt_or_gt_of_ne hx₁ with l | r
  · obtain ⟨v, xv, hv, zv⟩ := between h l (by norm_num) zx a
    obtain ⟨t, lower, upper, zero⟩ := fourth_zero_above h₁ h₂ h₃ hv hu₁ hu₀ (by norm_num) zv a₁ zu b₁
    exact ⟨t, (hlx.trans xv.le).trans lower.le, upper, zero⟩
  · rcases lt_or_gt_of_ne hx₀ with l' | r'
    · obtain ⟨v, hv₁, hv, zv⟩ := between h r hx a zx
      obtain ⟨w, hw, hw₀, zw⟩ := between h l' (by norm_num) zx b
      obtain ⟨t, lower, upper, zero⟩ := fourth_zero_above h₁ h₂ h₃ hv₁ (hv.trans hw) hw₀ (by norm_num) a₁ zv zw b₁
      exact ⟨t, hlo.trans lower.le, upper, zero⟩
    · obtain ⟨v, hv, hvx, zv⟩ := between h r' hx b zx
      obtain ⟨t, lower, upper, zero⟩ := fourth_zero_above h₁ h₂ h₃ hu₁ hu₀ hv (hvx.trans hx) a₁ zu b₁ zv
      exact ⟨t, hlo.trans lower.le, upper, zero⟩

private theorem fourth_zero {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Derivative f₁ f₂) (h₂ : Derivative f₂ f₃) (h₃ : Derivative f₃ f₄)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (za : f₁ a = 0) (zb : f₁ b = 0) (zc : f₁ c = 0) (zd : f₁ d = 0) :
    ∃ t < 1, f₄ t = 0 :=
  let ⟨_, _, ub, zu⟩ := between h₁ hab ((hbc.trans hcd).trans hd) za zb
  let ⟨_, bv, vc, zv⟩ := between h₁ hbc (hcd.trans hd) zb zc
  let ⟨_, cw, wd, zw⟩ := between h₁ hcd hd zc zd
  let ⟨_, _, mv, zm⟩ := between h₂ (ub.trans bv) ((vc.trans hcd).trans hd) zu zv
  let ⟨_, vn, nw, zn⟩ := between h₂ (vc.trans cw) (wd.trans hd) zv zw
  let ⟨t, _, tn, zt⟩ := between h₃ (mv.trans vn) ((nw.trans wd).trans hd) zm zn
  ⟨t, ((tn.trans nw).trans wd).trans hd, zt⟩

/-- Two double contact zeros and a third distinct zero force a zero of the fourth derivative. -/
theorem double_contact_rolle {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (h : Derivative f f₁)
    (h₁ : Derivative f₁ f₂) (h₂ : Derivative f₂ f₃) (h₃ : Derivative f₃ f₄)
    (a : f (-1) = 0) (b : f 0 = 0) (a₁ : f₁ (-1) = 0) (b₁ : f₁ 0 = 0)
    {x : ℝ} (hx : x < 1) (hx₁ : x ≠ -1) (hx₀ : x ≠ 0) (zx : f x = 0) :
    ∃ t < 1, f₄ t = 0 := by
  obtain ⟨u, hu₁, hu₀, zu⟩ := between h (by norm_num : (-1:ℝ) < 0) (by norm_num) a b
  rcases lt_or_gt_of_ne hx₁ with l | r
  · obtain ⟨v, _, hv, zv⟩ := between h l (by norm_num) zx a
    exact fourth_zero h₁ h₂ h₃ hv hu₁ hu₀ (by norm_num) zv a₁ zu b₁
  · rcases lt_or_gt_of_ne hx₀ with l' | r'
    · obtain ⟨v, hv₁, hv, zv⟩ := between h r hx a zx
      obtain ⟨w, hw, hw₀, zw⟩ := between h l' (by norm_num) zx b
      exact fourth_zero h₁ h₂ h₃ hv₁ (hv.trans hw) hw₀ (by norm_num) a₁ zv zw b₁
    · obtain ⟨v, hv, hvx, zv⟩ := between h r' hx b zx
      exact fourth_zero h₁ h₂ h₃ hu₁ hu₀ hv (hvx.trans hx) a₁ zu b₁ zv

/-- Function and its first four derivatives on the interval preceding the pole. -/
structure Jet where
  val : ℝ → ℝ
  d₁ : ℝ → ℝ
  d₂ : ℝ → ℝ
  d₃ : ℝ → ℝ
  d₄ : ℝ → ℝ
  h₀ : Derivative val d₁
  h₁ : Derivative d₁ d₂
  h₂ : Derivative d₂ d₃
  h₃ : Derivative d₃ d₄

def Jet.sub (f g : Jet) : Jet :=
  ⟨f.val-g.val, f.d₁-g.d₁, f.d₂-g.d₂, f.d₃-g.d₃, f.d₄-g.d₄,
   fun x hx => (f.h₀ x hx).sub (g.h₀ x hx), fun x hx => (f.h₁ x hx).sub (g.h₁ x hx),
   fun x hx => (f.h₂ x hx).sub (g.h₂ x hx), fun x hx => (f.h₃ x hx).sub (g.h₃ x hx)⟩

def Jet.scale (a : ℝ) (f : Jet) : Jet :=
  ⟨fun x => a*f.val x, fun x => a*f.d₁ x, fun x => a*f.d₂ x, fun x => a*f.d₃ x,
   fun x => a*f.d₄ x, fun x hx => (f.h₀ x hx).const_mul a, fun x hx => (f.h₁ x hx).const_mul a,
   fun x hx => (f.h₂ x hx).const_mul a, fun x hx => (f.h₃ x hx).const_mul a⟩

open Polynomial in
def polyJet (p : Polynomial ℝ) : Jet :=
  ⟨(fun x => p.eval x), (fun x => p.derivative.eval x), (fun x => p.derivative.derivative.eval x),
   (fun x => p.derivative.derivative.derivative.eval x), (fun x => p.derivative.derivative.derivative.derivative.eval x),
   fun x _ => p.hasDerivAt x, fun x _ => p.derivative.hasDerivAt x,
   fun x _ => p.derivative.derivative.hasDerivAt x, fun x _ => p.derivative.derivative.derivative.hasDerivAt x⟩

open Polynomial in
private def contactPoly : Polynomial ℝ := X^4 + C 2 * X^3 + X^2

private def contact (x : ℝ) := x^2 * (x+1)^2

private theorem contact_val (x : ℝ) : (polyJet contactPoly).val x = contact x := by
  simp [polyJet, contactPoly, contact] <;> ring

private theorem contact_jet :
    (polyJet contactPoly).val (-1) = 0 ∧ (polyJet contactPoly).val 0 = 0 ∧
    (polyJet contactPoly).d₁ (-1) = 0 ∧ (polyJet contactPoly).d₁ 0 = 0 ∧
    ∀ t : ℝ, (polyJet contactPoly).d₄ t = 24 := by
  norm_num [polyJet, contactPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow]

/-- A residual with double zeros at both nodes and nonnegative fourth derivative
has the sign of the (nonnegative) Hermite contact polynomial. -/
theorem residual_nonneg_on {lo : ℝ} (hlo : lo ≤ -1) (f : Jet) (h : ∀ t, lo ≤ t → t < 1 → 0 ≤ f.d₄ t)
    (a : f.val (-1) = 0) (b : f.val 0 = 0) (a₁ : f.d₁ (-1) = 0) (b₁ : f.d₁ 0 = 0)
    {x : ℝ} (hlx : lo ≤ x) (hx : x < 1) : 0 ≤ f.val x := by
  by_contra! hn
  have hx₁ : x ≠ -1 := fun e => (e ▸ hn).ne a
  have hx₀ : x ≠ 0 := fun e => (e ▸ hn).ne b
  have hc : 0 < contact x := mul_pos (sq_pos_of_ne_zero hx₀)
    (sq_pos_of_ne_zero (by intro e; exact hx₁ (by linarith)))
  let k := f.val x / contact x
  let g := f.sub (Jet.scale k (polyJet contactPoly))
  obtain ⟨z₁, z₀, d₁, d₀, d₄⟩ := contact_jet
  have zg₁ : g.val (-1) = 0 := by simp [g, Jet.sub, Jet.scale, a, z₁]
  have zg₀ : g.val 0 = 0 := by simp [g, Jet.sub, Jet.scale, b, z₀]
  have dg₁ : g.d₁ (-1) = 0 := by simp [g, Jet.sub, Jet.scale, a₁, d₁]
  have dg₀ : g.d₁ 0 = 0 := by simp [g, Jet.sub, Jet.scale, b₁, d₀]
  have zgx : g.val x = 0 := by simp [g, Jet.sub, Jet.scale, contact_val, k, hc.ne']
  obtain ⟨t, hlt, ht, zero⟩ := double_contact_rolle_above hlo g.h₀ g.h₁ g.h₂ g.h₃ zg₁ zg₀ dg₁ dg₀ hx hx₁ hx₀ zgx hlx
  change f.d₄ t - k * (polyJet contactPoly).d₄ t = 0 at zero
  rw [d₄] at zero
  linarith only [h t hlt ht, zero, (div_neg_of_neg_of_pos hn hc : k < 0)]

theorem residual_nonneg (f : Jet) (h : ∀ t < 1, 0 ≤ f.d₄ t)
    (a : f.val (-1) = 0) (b : f.val 0 = 0) (a₁ : f.d₁ (-1) = 0) (b₁ : f.d₁ 0 = 0)
    {x : ℝ} (hx : x < 1) : 0 ≤ f.val x := by
  by_contra! hn
  have hx₁ : x ≠ -1 := fun e => (e ▸ hn).ne a
  have hx₀ : x ≠ 0 := fun e => (e ▸ hn).ne b
  have hc : 0 < contact x := mul_pos (sq_pos_of_ne_zero hx₀)
    (sq_pos_of_ne_zero (by intro e; exact hx₁ (by linarith)))
  let k := f.val x / contact x
  let g := f.sub (Jet.scale k (polyJet contactPoly))
  obtain ⟨z₁, z₀, d₁, d₀, d₄⟩ := contact_jet
  have zg₁ : g.val (-1) = 0 := by simp [g, Jet.sub, Jet.scale, a, z₁]
  have zg₀ : g.val 0 = 0 := by simp [g, Jet.sub, Jet.scale, b, z₀]
  have dg₁ : g.d₁ (-1) = 0 := by simp [g, Jet.sub, Jet.scale, a₁, d₁]
  have dg₀ : g.d₁ 0 = 0 := by simp [g, Jet.sub, Jet.scale, b₁, d₀]
  have zgx : g.val x = 0 := by simp [g, Jet.sub, Jet.scale, contact_val, k, hc.ne']
  obtain ⟨t, ht, zero⟩ := double_contact_rolle g.h₀ g.h₁ g.h₂ g.h₃ zg₁ zg₀ dg₁ dg₀ hx hx₁ hx₀ zgx
  change f.d₄ t - k * (polyJet contactPoly).d₄ t = 0 at zero
  rw [d₄] at zero
  linarith only [h t ht, zero, (div_neg_of_neg_of_pos hn hc : k < 0)]

open Polynomial in
private def cubic (f : Jet) : Polynomial ℝ :=
  let R := f.val (-1) - f.val 0 + f.d₁ 0
  let S := f.d₁ (-1) - f.d₁ 0
  C (f.val 0) + C (f.d₁ 0) * X + C (S+3*R) * X^2 + C (S+2*R) * X^3

/-- Error of the cubic Hermite interpolant at -1,-1,0,0. -/
def error (f : Jet) (x : ℝ) := f.val x - (cubic f).eval x

theorem error_nonneg_on {lo : ℝ} (hlo : lo ≤ -1) (f : Jet) (hf : ∀ t, lo ≤ t → t < 1 → 0 ≤ f.d₄ t) {x : ℝ} (hlx : lo ≤ x) (hx : x < 1) :
    0 ≤ error f x := by
  apply residual_nonneg_on hlo (f.sub (polyJet (cubic f))) _ _ _ _ _ hlx hx <;>
    simp [Jet.sub, polyJet, cubic, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow] <;> first | exact hf | ring

theorem error_nonneg (f : Jet) (hf : ∀ t < 1, 0 ≤ f.d₄ t) {x : ℝ} (hx : x < 1) :
    0 ≤ error f x := by
  apply residual_nonneg (f.sub (polyJet (cubic f))) _ _ _ _ _ hx <;>
    simp [Jet.sub, polyJet, cubic, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow] <;> first | exact hf | ring

/-- Coefficients in the cubic used by the two double contacts. -/
theorem error_eq (f : Jet) (x : ℝ) :
    let R := f.val (-1) - f.val 0 + f.d₁ 0
    let S := f.d₁ (-1) - f.d₁ 0
    error f x = f.val x - (f.val 0 + f.d₁ 0*x + (S+3*R)*x^2 + (S+2*R)*x^3) := by
  simp [error, cubic]

theorem error_sub (f g : Jet) (x : ℝ) : error (f.sub g) x = error f x - error g x := by
  simp [error, cubic, Jet.sub] <;> ring

theorem error_scale (c : ℝ) (f : Jet) (x : ℝ) : error (f.scale c) x = c*error f x := by
  simp [error, cubic, Jet.scale] <;> ring

def pole (y x : ℝ) := (1-x)^(-y)

private theorem pole_deriv (y : ℝ) : Derivative (pole y) (fun x => y*pole (y+1) x) := by
  intro x hx
  have hbase : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hd := hbase.rpow_const (p := -y) (Or.inl (by dsimp; linarith : (fun t : ℝ => 1-t) x ≠ 0))
  change HasDerivAt (fun u : ℝ => (1-u)^(-y)) (y*(1-x)^(-(y+1))) x
  simpa only [show -(y+1) = -y-1 by ring, neg_one_mul, neg_neg] using hd

private def jetStep (a y : ℝ) (x : ℝ) := a * pole y x

private theorem jetStep_deriv (a y : ℝ) : Derivative (jetStep a y) (jetStep (a*y) (y+1)) :=
  fun x hx => by
    change HasDerivAt (fun t => a * pole y t) ((a*y)*pole (y+1) x) x
    simpa only [mul_assoc] using (pole_deriv y x hx).const_mul a

/-- (1-x)^{-y}, with its four explicit successive derivatives. -/
def poleJet (y : ℝ) : Jet :=
  ⟨pole y, jetStep y (y+1), jetStep (y*(y+1)) (y+1+1),
   jetStep (y*(y+1)*(y+1+1)) (y+1+1+1),
   jetStep (y*(y+1)*(y+1+1)*(y+1+1+1)) (y+1+1+1+1),
   pole_deriv y, jetStep_deriv _ _, jetStep_deriv _ _, jetStep_deriv _ _⟩

/-- Compare fourth derivatives, then apply the same comparison to interpolation errors. -/
theorem error_compare (f g h : Jet) (a b : ℝ)
    (hf : ∀ t < 1, a*g.d₄ t + b*h.d₄ t ≤ f.d₄ t) {x : ℝ} (hx : x < 1) :
    a*error g x + b*error h x ≤ error f x := by
  have hz := error_nonneg ((f.sub (g.scale a)).sub (h.scale b))
    (fun t ht => show 0 ≤ f.d₄ t - a*g.d₄ t - b*h.d₄ t by linarith only [hf t ht]) hx
  simp only [error_sub, error_scale] at hz
  linarith

def fourthFactor (y : ℝ) := y*(y+1)*(y+2)*(y+3)

theorem pole_fourth (y t : ℝ) :
    (poleJet y).d₄ t = fourthFactor y * pole (y+4) t := by
  unfold poleJet jetStep fourthFactor
  ring_nf

private theorem pole_one_error {x : ℝ} (hx : x < 1) :
    error (poleJet 1) x = contact x / (4*(1-x)) := by
  have hne : 1-x ≠ 0 := by linarith
  norm_num [error, poleJet, jetStep, pole, cubic, contact, Real.rpow_neg_one,
    show (-(1+1):ℝ) = -(2:ℕ) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1)]
  field_simp
  ring

private theorem pole_two_error {x : ℝ} (hx : x < 1) :
    error (poleJet 2) x = 5 * (contact x / (4*(1-x))) * ((3+1/(1-x))/5) := by
  have hne : 1-x ≠ 0 := by linarith
  have hn : 0 ≤ 1-x := by linarith
  norm_num [error, poleJet, jetStep, pole, cubic, contact, Real.rpow_neg hn,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1)]
  field_simp
  ring

private theorem quartic_error (x : ℝ) : error (polyJet contactPoly) x = contact x := by
  obtain ⟨a,b,c,d,_⟩ := contact_jet
  simp [error, cubic, a,b,c,d,contact_val]

/-- Supporting affine function for both convex ranges of a real power. -/
private theorem power_tangent {q v z : ℝ} (hq : q ≤ 0 ∨ 1 ≤ q) (hv : 0 < v) (hz : 0 < z) :
    v^q * (1 + q*(z/v-1)) ≤ z^q := by
  have ht : 0 < z/v := div_pos hz hv
  have scalar : 1+q*(z/v-1) ≤ (z/v)^q := by
    rcases hq with hn | hp
    · rw [Real.rpow_def_of_pos ht]
      linarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos ht) hn,
        Real.add_one_le_exp (Real.log (z/v)*q)]
    · simpa only [add_sub_cancel] using one_add_mul_self_le_rpow_one_add
        (s := z/v-1) (by linarith only [ht]) hp
  calc _ ≤ v^q * (z/v)^q := mul_le_mul_of_nonneg_left scalar (Real.rpow_pos_of_pos hv _).le
       _ = _ := by rw [← Real.mul_rpow hv.le ht.le, mul_div_cancel₀ z hv.ne']

private theorem pole_eq {t : ℝ} (ht : t < 1) (y : ℝ) : pole y t = ((1-t)⁻¹)^y := by
  rw [pole, Real.rpow_neg (by linarith : 0 ≤ 1-t), Real.inv_rpow (by linarith : 0 ≤ 1-t)]

private theorem normalized_fourth {y t : ℝ} (hy : 0 < y) (ht : t < 1) :
    ((poleJet y).scale (24/fourthFactor y)).d₄ t = 24*((1-t)⁻¹)^(y+4) := by
  have hn : 0 < fourthFactor y := by unfold fourthFactor; positivity
  change (24 / fourthFactor y) * (poleJet y).d₄ t = _
  rw [pole_fourth, pole_eq ht]
  field_simp

private def unitFive := poleJet 1
private def unitSix := (poleJet 2).scale (1/5)
private def normalized (y : ℝ) := (poleJet y).scale (24/fourthFactor y)
private def meanFive (x : ℝ) := 1/(4*(1-x))
private def ratio (x : ℝ) := (3+1/(1-x))/5

private theorem unit_five_fourth {t : ℝ} (ht : t < 1) :
    unitFive.d₄ t = 24*((1-t)⁻¹)^(5:ℕ) := by
  rw [unitFive, pole_fourth, pole_eq ht]
  norm_num [fourthFactor]

private theorem unit_six_fourth {t : ℝ} (ht : t < 1) :
    unitSix.d₄ t = 24*((1-t)⁻¹)^(6:ℕ) := by
  change (1/5:ℝ) * (poleJet 2).d₄ t = _
  rw [pole_fourth, pole_eq ht]
  norm_num [fourthFactor] <;> ring

private theorem error_five {x : ℝ} (hx : x < 1) :
    error unitFive x = contact x * meanFive x := by
  rw [unitFive, pole_one_error hx, meanFive]
  ring

private theorem error_six {x : ℝ} (hx : x < 1) :
    error unitSix x = contact x * meanFive x * ratio x := by
  rw [unitSix, error_scale, pole_two_error hx, meanFive, ratio]
  ring

/-- The reciprocal and squared reciprocal yield the weighted moment bound for 0<y≤1. -/
private theorem low_bound {y x : ℝ} (hy : 0 < y) (hy' : y ≤ 1) (hx : x < 1) :
    contact x * meanFive x * (ratio x)^(y-1) ≤ error (normalized y) x := by
  let r := y-1
  let v := ratio x
  have hv : 0 < v := by dsimp [v, ratio]; positivity
  let a := v^r * (1-r)
  let b := v^r * r/v
  have point (t : ℝ) (ht : t < 1) :
      a * unitFive.d₄ t + b * unitSix.d₄ t ≤ (normalized y).d₄ t := by
    let Z := (1-t)⁻¹
    have hZ : 0 < Z := inv_pos.mpr (sub_pos.mpr ht)
    have tangent := mul_le_mul_of_nonneg_right (power_tangent (Or.inl (show r ≤ 0 by dsimp [r]; linarith)) hv hZ)
      (show 0 ≤ 24 * Z^5 by positivity)
    rw [unit_five_fourth ht, unit_six_fourth ht, normalized, normalized_fourth hy ht]
    change a*(24*Z^5) + b*(24*Z^6) ≤ 24*Z^(y+4)
    rw [show y+4 = r+(5:ℕ) by dsimp [r]; ring, Real.rpow_add hZ, Real.rpow_natCast]
    dsimp [a,b] at *
    convert tangent using 1 <;> first | rfl | ring
  have h := error_compare (normalized y) unitFive unitSix a b point hx
  rw [error_five hx, error_six hx] at h
  change contact x * meanFive x * v^r ≤ _
  change a*(contact x*meanFive x) + b*(contact x*meanFive x*v) ≤ _ at h
  dsimp [a,b] at h
  field_simp [hv.ne'] at h
  linarith only [h]

private theorem high_bound {y x : ℝ} (hy : 1 ≤ y) (hx : x < 1) :
    contact x * (meanFive x)^((y+4)/5) ≤ error (normalized y) x := by
  let q := (y+4)/5
  let m := meanFive x
  have hm : 0 < m := by dsimp [m,meanFive]; positivity
  let a := m^q * (1-q)
  let b := m^q * q/m
  have point (t : ℝ) (ht : t < 1) :
      a*(polyJet contactPoly).d₄ t + b*unitFive.d₄ t ≤ (normalized y).d₄ t := by
    let Z := (1-t)⁻¹
    have hZ : 0 < Z := inv_pos.mpr (sub_pos.mpr ht)
    have hh := power_tangent (Or.inr (show 1 ≤ q by dsimp [q]; linarith)) hm (pow_pos hZ 5)
    have hp : (Z^5)^q = Z^(y+4) := by
      rw [← Real.rpow_natCast_mul hZ.le]
      congr 1 <;> dsimp [q] <;> ring
    rw [hp] at hh
    rw [contact_jet.2.2.2.2, unit_five_fourth ht, normalized, normalized_fourth (by linarith) ht]
    change a*24 + b*(24*Z^5) ≤ 24*Z^(y+4)
    dsimp [a,b]
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 24) using 1 <;> first | rfl | ring
  have h := error_compare (normalized y) (polyJet contactPoly) unitFive a b point hx
  rw [quartic_error, error_five hx] at h
  change contact x * m^q ≤ _
  change a*contact x + b*(contact x*m) ≤ _ at h
  dsimp [a,b] at h
  field_simp [hm.ne'] at h
  linarith only [h]

private theorem physical_bounds {x : ℝ} (hl : -(7/5) ≤ x) (hx : x < 1) :
    (5/8 : ℝ) ≤ ratio x ∧ (5/8 : ℝ)^5 ≤ meanFive x := by
  have hd : 0 < 1-x := by linarith
  have hu : 1-x ≤ 12/5 := by linarith
  constructor
  · unfold ratio
    have hrec : (5/12 : ℝ) ≤ 1/(1-x) := (le_div_iff₀ hd).2 (by linarith)
    linarith
  · unfold meanFive
    exact (le_div_iff₀ (by positivity)).2 (by linarith only [hu])

/-- Quantitative fourth Hermite remainder (Appendix A), including both contacts. -/
theorem quantitative_error {y x : ℝ} (hy : 0 < y) (hl : -(7/5) ≤ x) (hx : x < 1) :
    (x^2 * (x+1)^2) * (1/(4*(1-x))) / ((3+1/(1-x))/5) * (5/8:ℝ)^y ≤
      (24/fourthFactor y) * error (poleJet y) x := by
  change contact x * meanFive x / ratio x * (5/8:ℝ)^y ≤ _
  rw [← error_scale]
  obtain ⟨hvlow, hmlow⟩ := physical_bounds hl hx
  have hv : 0 < ratio x := lt_of_lt_of_le (by norm_num) hvlow
  have hm : 0 < meanFive x := lt_of_lt_of_le (by norm_num) hmlow
  have hc : 0 ≤ contact x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcm := mul_nonneg hc hm.le
  rcases le_or_gt y 1 with h | h
  · apply le_trans _ (low_bound hy h hx)
    rw [Real.rpow_sub_one hv.ne']
    calc _ ≤ contact x * meanFive x / ratio x * (ratio x)^y :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hvlow hy.le)
             (div_nonneg hcm hv.le)
         _ = _ := by ring
  · let r := (y-1)/5
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hex : (5/8:ℝ)^(y-1) ≤ (meanFive x)^r := by
      have hpow := Real.rpow_le_rpow (by positivity) hmlow hr
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 5/8)] at hpow
      simpa only [show ((5:ℕ):ℝ)*r = y-1 by dsimp [r]; push_cast; ring] using hpow
    apply le_trans _ (high_bound h.le hx)
    rw [show (y+4)/5 = 1+r by dsimp [r]; ring, Real.rpow_add hm, Real.rpow_one,
      show (5/8:ℝ)^y = (5/8:ℝ)^(y-1) * (5/8) by
        rw [Real.rpow_sub_one (by norm_num : (5/8:ℝ) ≠ 0)]; ring]
    have hv' : (5/8:ℝ) / ratio x ≤ 1 := (div_le_one hv).mpr hvlow
    calc _ = (contact x * meanFive x) * ((5/8:ℝ)/ratio x * (5/8:ℝ)^(y-1)) := by ring
         _ ≤ (contact x * meanFive x) * (meanFive x)^r :=
           mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hv'
             (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 5/8) _).le).trans
             (by simpa only [one_mul] using hex : 1 * (5/8:ℝ)^(y-1) ≤ (meanFive x)^r)) hcm
         _ = _ := by ring

end Riesz10S3.Hermite
