import RieszProof.ScalarCertShellData

namespace Riesz10S3.ScalarShell

noncomputable section

def D (p : ℝ) := p + 4 + (2*p-4) * (2 : ℝ)^p
def U (p : ℝ) := p + 3 + (p-3) * (2 : ℝ)^p
def lam (p : ℝ) := U p / 12905.859375
def h (p : ℝ) := 10/3 * (D p - 38642.578125 * lam p)
def d (p : ℝ) := 0.3 * (D p - p) - 0.6 * 19303.7890625 * lam p
def K0 (p : ℝ) := 24/49 * ((5/6 : ℝ)^p - 1 + p/5 - D p/30 + 4*U p/25)
def Kprime (p : ℝ) :=
  24/49 * (p*(5/6 : ℝ)^p/6 - p/5 + 11*D p/180 - 8*U p/25) + 101/42 * K0 p
def price (p x : ℝ) :=
  let b := 5 / (6-x)
  let v := (x-1)*2/5
  let L := (x-1)^2*(x-7/2)^2
  let B := 383.4375 + 52.5*x + x^2/4 - 3*x^3 - x^4
  (6-x)/L * (b^p - 1 - (v/2)*p + (v/2 - (b-1))*D p + v^2*U p) - B*lam p

private theorem split_three {b : ℝ} (hb : 0 < b) (p : ℝ) : b^p = b^(3:ℕ) * b^(p-3) := by
  convert (Real.rpow_add hb 3 (p-3)) using 1 <;> norm_num

/-- All ten uniform shell tests in the manuscript, at their exact rational cutpoints. -/
theorem coefficient_bounds {p : ℝ} (hl : 2.70 ≤ p) (hu : p ≤ 3.05) :
    0.0035 < Kprime p - 53*lam p ∧ 15 < h p ∧ d p < 0.62 ∧
    0.4*(-0.14)/41 < price p 0 ∧ 0.4*0.03/(41-6*0.30) < price p 0.30 ∧
    0.4*0.06/(41-6*0.34) < price p 0.34 ∧ 0.4*0.12/(41-6*0.42) < price p 0.42 ∧
    0.4*0.33/(41-6*0.66) < price p 0.66 ∧ 0.4*0.70/(41-6*1.05) < price p 1.05 ∧
    0.4*0.70/5 < price p 2.5 := by
  have l : -0.3 ≤ p-3 := by linarith
  have u : p-3 ≤ 0.05 := by linarith
  have h₁ := slope.positive l u
  have h₂ := harmonic.positive l u
  have h₃ := cost.positive l u
  have h₄ := atPoint0.positive l u
  have h₅ := atPoint1.positive l u
  have h₆ := atPoint2.positive l u
  have h₇ := atPoint3.positive l u
  have h₈ := atPoint4.positive l u
  have h₉ := atPoint5.positive l u
  have h₁₀ := atPoint6.positive l u
  norm_num [ScalarCover.Form.val, slope.form, harmonic.form, cost.form, atPoint0.form,
    atPoint1.form, atPoint2.form, atPoint3.form, atPoint4.form, atPoint5.form, atPoint6.form,
    price, Kprime, K0, h, d, lam, U, D] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ ⊢
  rw [split_three (by norm_num : (0:ℝ) < 2) p, split_three (by norm_num : (0:ℝ) < 5/6) p,
    split_three (by norm_num : (0:ℝ) < 50/57) p, split_three (by norm_num : (0:ℝ) < 250/283) p,
    split_three (by norm_num : (0:ℝ) < 250/279) p, split_three (by norm_num : (0:ℝ) < 250/267) p,
    split_three (by norm_num : (0:ℝ) < 100/99) p, split_three (by norm_num : (0:ℝ) < 10/7) p]
  norm_num
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃],
    by linarith only [h₄], by linarith only [h₅], by linarith only [h₆],
    by linarith only [h₇], by linarith only [h₈], by linarith only [h₉], by linarith only [h₁₀]⟩

/-- Marked LP slack and derivative margins at the left cutpoint. -/
theorem marked_shell_margins :
    let t : ℝ := 0.479
    let g₀ : ℝ := 10618564047083941/17179869184000000
    let g₁ : ℝ := 345155379865/2^40
    let g₂ : ℝ := 394181465773/(3*2^40)
    let g₃ : ℝ := 28646253585/2^40
    let g₆ : ℝ := 6003421427/(7*2^40)
    let g := g₀ + 2*g₁*t + g₂*(4*t^2-1) + g₃*(8*t^3-4*t) + g₆*(64*t^6-80*t^4+24*t^2-1)
    0.06 < 1/(2*(1-t)) - g ∧ 1.8 < 1/(2*(1-t)^2) ∧
      2*0.315 + 8*0.120*(0.57:ℝ) + 0.027*(24*0.57^2-4) + 0.0008*(384*0.57^5+48*0.57) < 1.4 := by
  norm_num

end
end Riesz10S3.ScalarShell
