import RieszProof.CellCertCensus
import RieszProof.CellCert
import CAP.UniPos.PolySound
import Mathlib.Data.Fin.VecNotation

/-! The common seven moment prices and the selected harmonic columns of a lower
fixed-target row in C8. The Chebyshev argument uses the original type interval. -/

namespace Riesz10S3.CellCert
noncomputable section

structure FixedRow where
  a : Rat
  target : Rat
  μ0 : Int
  μ1 : Int
  μ2 : Int
  μ3 : Int
  μ4 : Int
  μ5 : Int
  μ6 : Int
  columns : List ColumnWeight

def chebAcc (x v w : ℝ) : List Int → ℝ
  | [] => 0
  | h :: tail => h * v + chebAcc x w (2 * x * w - v) tail

def chebSeries (u : ℝ) (coeffs : List Int) : ℝ := chebAcc (2 * u - 1) 1 (2 * u - 1) coeffs

/-- `u = (t-l)/(r-l)` for the original interval. Coefficients of the selected
columns include the integral weights (in units of 10⁻⁷) and endpoint counts. -/
def fixedPrice (r : FixedRow) (coeffs : List Int) (u t : ℝ) : ℝ :=
  let g := contactProduct t
  let x := 3 * (1 + t)
  let h := 1 / (2 * (1 - t)) - 1 / 2
  let c := 2*t+2/9
  let j := (54 / 5) * g^2 / denominator t
  (1 - (r.a : ℝ)) * h + (r.target : ℝ) *
    ((x^7 - seventhMean)/300000 + (x^6/62500 - 0.0106)*g^2) +
    chebSeries u coeffs / (10^7 * 2^40) -
    (r.μ0*c + r.μ1*(2*t^2-1/3) + r.μ2*(12*h+5*j/12-c) +
     r.μ3*(2*t^3-t+1/9) + r.μ4*(x^7/seventhMean-1) +
     r.μ5*(0.65*j-c) + r.μ6*(0.001695/45-h)) / 10^7

def fixedNumerator (r : FixedRow) (coeffs : List Int) (u t : ℝ) : ℝ :=
  let g := contactProduct t
  let x := 3 * (1 + t)
  let d := denominator t
  let h := t * (23 - 18*t)/2
  let c := (2*t+2/9)*d
  let j := (54 / 5) * g^2
  (1 - (r.a : ℝ)) * h + (r.target : ℝ) *
    ((x^7 - seventhMean)/300000 + (x^6/62500 - 0.0106)*g^2) * d +
    chebSeries u coeffs / (10^7 * 2^40) * d -
    (r.μ0*c + r.μ1*(2*t^2-1/3)*d + r.μ2*(12*h+5*j/12-c) +
     r.μ3*(2*t^3-t+1/9)*d + r.μ4*(x^7/seventhMean-1)*d +
     r.μ5*(0.65*j-c) + r.μ6*(0.001695/45*d-h)) / 10^7

theorem fixedPrice_mul (r : FixedRow) (coeffs : List Int) (u t : ℝ) (ht : t < 1) :
    fixedPrice r coeffs u t * denominator t = fixedNumerator r coeffs u t := by
  have hd : 0 < denominator t := mul_pos (sub_pos.mpr ht) (by linarith)
  have hh : (1 / (2 * (1 - t)) - 1 / 2) * denominator t = t * (23 - 18*t) / 2 := by
    unfold denominator
    field_simp [ne_of_gt (sub_pos.mpr ht)]
    ring
  have hj := div_mul_cancel₀ ((54 / 5 : ℝ) * contactProduct t ^ 2) hd.ne'
  unfold fixedPrice fixedNumerator
  linear_combination (1 - (r.a : ℝ) - ((r.μ2 : ℝ) * 12 - r.μ6) / 10^7) * hh -
    (((r.μ2 : ℝ) * 5 / 12 + (r.μ5 : ℝ) * 0.65) / 10^7) * hj

/-- Bridge from Lean4CAP's packed real polynomial to the stated physical price. -/
theorem fixed_bound {r : FixedRow} {coeffs : List Int} {u t price scale : ℝ}
    (ht : t < 1) (hs : 0 < scale) {p : CAP.UniPos.PParams} {pp : Nat}
    (hpos : 0 ≤ CAP.UniPos.pEvalG p pp u)
    (identity : CAP.UniPos.pEvalG p pp u =
      scale * (fixedNumerator r coeffs u t - price * denominator t)) :
    price ≤ fixedPrice r coeffs u t := by
  rw [identity, ← fixedPrice_mul r coeffs u t ht, ← sub_mul] at hpos
  have hd : 0 < denominator t := mul_pos (sub_pos.mpr ht) (by linarith)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hpos hs) hd)

end
end Riesz10S3.CellCert
