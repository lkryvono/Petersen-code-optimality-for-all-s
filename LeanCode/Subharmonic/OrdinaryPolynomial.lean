module

public import CAP.Core.Packed
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Factorial.Basic

/-! The rational polynomials of section 4 of `pentagons.tex`. Coefficients
are listed in ascending order. Every price is an integer in units of 10⁻¹⁰. -/

@[expose] public section
namespace Subharmonic.Ordinary

abbrev Poly := List ℚ

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (c : ℚ) (p : Poly) : Poly := p.map (c * ·)

def sub (p q : Poly) : Poly := add p (scale (-1) q)

def timesLinear (a b : ℚ) (p : Poly) : Poly := add (scale a p) (0 :: scale b p)

/-- Numerator of the coefficient polynomial `cₖ(2b)`, evaluated in base
2²⁵⁶. Its nonnegative coefficients sum to at most 47!, below the base. -/
def packedProduct : ℕ → ℕ
  | 0 => 1
  | d+1 => packedProduct d * (d+1 + (2 <<< 256))

/-- Degree-45 Bernstein control of the coefficient of zᵏ. For k ≥ 2,
cₖ(2b) = 2 ∏ⱼ (j+2b) / k! for j = 1,…,k−2. The j-th monomial has
control binom(i,j)/binom(45,j). -/
def control (i k : ℕ) : ℚ :=
  if k ≤ 2 then 1 else
    let digits := packedProduct (k-2)
    let numerator := ((List.range (min i (k-2) + 1)).map fun j =>
      CAP.slot 256 digits j * (i.factorial / (i-j).factorial) * (45-j).factorial).sum
    (2 * numerator : ℕ) / ((k.factorial * Nat.factorial 45 : ℕ) : ℚ)

/-- Power sums of 3±√5, used to evaluate the two noncentral Q contacts. -/
def contactPowers : ℕ → ℤ × ℤ
  | 0 => (2,6)
  | k+1 => let (a,b) := contactPowers k; (b,6*b-4*a)

def refMean (k : ℕ) : ℚ :=
  (10 * (contactPowers k).1 + 25 * (4:ℤ)^k : ℤ) / (45 * (8:ℚ)^k)

def tailAllowance : ℚ := 3 * (2/3 : ℚ)^48

/-- Lᵢ including its reference mean and the geometric tail allowance. -/
def objective (i : ℕ) : Poly :=
  let cs := (List.range 47).map fun j => control i (j+1)
  let c := -(((List.range 47).map fun j => control i (j+1) * refMean (j+1)).sum) - tailAllowance
  c :: cs

def centeredPower (k : ℕ) : Poly :=
  sub (List.replicate k 0 ++ [1]) [refMean k]

/-- Consecutive Chebyshev polynomials Uₖ(2z−1), Uₖ₊₁(2z−1). -/
def chebyshevPair : ℕ → Poly × Poly
  | 0 => ([1], [-2,4])
  | k+1 => let (u,v) := chebyshevPair k; (v, sub (timesLinear (-2) 4 v) u)

def ultraspherical (k : ℕ) : Poly :=
  add [1/9] (scale (1/((k : ℚ)+1)) (chebyshevPair k).1)

def price (row : List ℤ) (j : ℕ) : ℚ := (row[j]?.getD 0 : ℤ) / (10^10 : ℚ)

def priced (row : List ℤ) : Poly :=
  add (scale (price row 3) (centeredPower 6))
    (add (scale (price row 4) (ultraspherical 1))
      (add (scale (price row 5) (ultraspherical 2))
        (scale (price row 6) (ultraspherical 3))))

def gain (row : List ℤ) : ℚ := price row 18 * (9/20000) + 45 * price row 19

/-- (1−z)(Lᵢ−∑ⱼ μⱼ Mⱼ−d)−η(2z−1)/4, degree at most 48. -/
def residual (i : ℕ) (row : List ℤ) : Poly :=
  sub (timesLinear 1 (-1) (sub (sub (objective i) (priced row)) [price row 19]))
    (scale (price row 18) [-1/4,1/2])

end Subharmonic.Ordinary
