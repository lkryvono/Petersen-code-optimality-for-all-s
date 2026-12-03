import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Riesz10S3.ScalarMiddle

noncomputable section

def eps : ℝ := 1 / 100000000
def polyExp (y : ℝ) := 2 * ∑ i ∈ Finset.range 16, (0.693147180559 * y) ^ i / (i.factorial : ℝ)
def D (y E : ℝ) := y + 5 + (2 * y - 2) * E
def U (y E : ℝ) := y + 4 + (y - 2) * E
def lam (y E : ℝ) := U y E / 12905.859375
def d (y E : ℝ) := 0.3 * (D y E - (1 + y)) - 0.6 * 19303.7890625 * lam y E
def hp (y E : ℝ) := (10/3) * (D y E - 38642.578125 * lam y E) - 12 * d y E

def dMargin (y E : ℝ) := d y E
def hMargin (y E : ℝ) := hp y E - 63 * eps
def lowPay (y E : ℝ) := lam y E - (7 * y / 5) * hp y E / 300000
def highPay (y E : ℝ) := lam y E - hp y E / 300000

end
end Riesz10S3.ScalarMiddle
