import Mathlib.Analysis.Real.Sqrt

/-! Scalar functions and the real-valued contract for the seven columns of Section 3. -/
namespace Subharmonic.Marked

noncomputable section

def qMinus : ℝ := (3 - Real.sqrt 5) / 8
def qPlus : ℝ := (3 + Real.sqrt 5) / 8
def reference (f : ℝ → ℝ) : ℝ := 10 * f qMinus + 25 * f (1 / 2) + 10 * f qPlus

def v (u : ℝ) : ℝ := 3 * u ^ 2 / 2 - u
def g (u w x : ℝ) : ℝ := x ^ 3 - u * x ^ 2 + v u * x - w
def S (u w x : ℝ) : ℝ := (x + 2 * u - 1) * g u w x ^ 2
def remainder (u w x : ℝ) : ℝ := S u w x / (1 - x)

/-- The surplus after clearing the four positive denominators. -/
def numerator (u w a : ℝ) : ℝ :=
  let c := a * (3/4)
  let m := a * qMinus
  let h := a * (1/2)
  let p := a * qPlus
  S u w c * (1-m) * (1-h) * (1-p)
    - 10 * S u w m * (1-c) * (1-h) * (1-p)
    - 25 * S u w h * (1-c) * (1-m) * (1-p)
    - 10 * S u w p * (1-c) * (1-m) * (1-h)

structure Row (a : ℝ) where
  lo : ℝ
  u : ℝ
  w : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  lower : lo ≤ a
  lo_pos : 0 < lo
  offset : 1 < 2 * u
  at_one : 0 < S u w 1
  coeffs : 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃
  division : ∀ x : ℝ, S u w 1 = S u w x +
    (1 - x) * (c₀ + c₁*x + c₂*x^2 + c₃*x^3 + x^6)
  cubic : 0 < g u w (lo * (3/4))
  slope : 0 < 3 * (lo * (3/4))^2 - 2*u*(lo * (3/4)) + v u
  bend : u < 3 * (lo * (3/4))
  marked : 0 < numerator u w a

end
end Subharmonic.Marked
