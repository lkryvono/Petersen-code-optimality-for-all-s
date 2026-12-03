import RieszProof.Basic
import RieszProof.Geometry
import S3N10.Basic

/-! Quantities in Theorem 1 of `pentagons.tex`. All sums are over unordered pairs. -/
noncomputable section
namespace Subharmonic

abbrev Cloud := Riesz10S3.Cloud
abbrev Q := Riesz10S3.Q
abbrev Congruent := Riesz10S3.Congruent
def UnitCloud (X : Cloud) : Prop := ∀ i, ‖X i‖ = 1
def Admissible (s : ℝ) (X : Cloud) : Prop :=
  UnitCloud X ∧ (0 ≤ s → Function.Injective X)

def pairSum (f : Fin 10 → Fin 10 → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, f i j

def z (X : Cloud) (i j : Fin 10) : ℝ := (1 + inner ℝ (X i) (X j)) / 2
def zSum (X : Cloud) (f : ℝ → ℝ) : ℝ := pairSum fun i j => f (z X i j)
def delta (X : Cloud) (f : ℝ → ℝ) : ℝ := zSum X f - zSum Q f
def CohnWoo : Prop := ∀ (X : Cloud), UnitCloud X → ∀ k : ℕ, 3 ≤ k → k ≤ 6 →
  0 ≤ delta X (fun v => v ^ k)
def w (v : ℝ) : ℝ := 1 / (4 * (1 - v))
def H (X : Cloud) : ℝ := S3N10.energyE X - 45/2
def E4 (X : Cloud) : ℝ := zSum X (fun v => (w v)^2)
def Capped (X : Cloud) : Prop := ∀ i j, i ≠ j → z X i j < 3/4
def psi (a v : ℝ) : ℝ := v / (1 - a*v)

/-- The repulsive convention includes the logarithmic potential at zero. -/
def pairPotential (s d : ℝ) : ℝ :=
  if s = 0 then -Real.log d else if 0 < s then d ^ (-s) else -(d ^ (-s))
def energy (s : ℝ) (X : Cloud) : ℝ :=
  pairSum fun i j => pairPotential s (dist (X i) (X j))

def minimumValue (s : ℝ) : ℝ :=
  if s = 0 then -5 * Real.log 5 - (25/2) * Real.log 2
  else (if 0 < s then 1 else -1) *
    (10 * ((5 - Real.sqrt 5) / 2) ^ (-s/2) + 25 * (2 : ℝ) ^ (-s/2) +
      10 * ((5 + Real.sqrt 5) / 2) ^ (-s/2))

end Subharmonic
