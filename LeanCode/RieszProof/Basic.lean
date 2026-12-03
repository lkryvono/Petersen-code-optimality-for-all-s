import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Theorem 1. Riesz minimizers for ten points on the three-sphere -/

noncomputable section
open Real

namespace Riesz10S3

abbrev Point := EuclideanSpace ℝ (Fin 4)
abbrev Cloud := Fin 10 → Point

/-- Ten distinct points of the unit sphere in ℝ⁴. -/
def IsConfiguration (X : Cloud) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- Riesz energy, with one term for each of the 45 unordered pairs i < j. -/
def energy (s : ℝ) (X : Cloud) : ℝ :=
  ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, dist (X i) (X j) ^ (-s)

/-- An orthogonal transformation of ℝ⁴ and a relabeling take Y to X. -/
def Congruent (X Y : Cloud) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)), ∀ i, X i = U (Y (σ i))

/-- Five vertices of a centered regular four-simplex. -/
def simplexVertex : Fin 5 → Point :=
  ![!₂[1, 1, 1, -1 / √5], !₂[1, -1, -1, -1 / √5],
    !₂[-1, 1, -1, -1 / √5], !₂[-1, -1, 1, -1 / √5], !₂[0, 0, 0, 4 / √5]]

/-- The unit vector pointing from the origin to the midpoint of edge ij. -/
def edgePoint (i j : Fin 5) : Point :=
  let v := simplexVertex i + simplexVertex j
  (1 / ‖v‖) • v

/-- The Petersen configuration, in lexicographic order of the simplex edges. -/
def P : Cloud :=
  ![edgePoint 0 1, edgePoint 0 2, edgePoint 0 3, edgePoint 0 4, edgePoint 1 2,
    edgePoint 1 3, edgePoint 1 4, edgePoint 2 3, edgePoint 2 4, edgePoint 3 4]

/-- Two regular pentagons in orthogonal coordinate planes. -/
def Q : Cloud := fun k =>
  let θ := 2 * π * (k : ℝ) / 5
  if (k : ℕ) < 5 then !₂[cos θ, sin θ, 0, 0] else !₂[0, 0, cos θ, sin θ]

end Riesz10S3
