import Showcase_WithProofs

/-!
# Sharp signed Riesz energy for ten points on the three-sphere

All definitions needed to read the theorem appear below. Its proof invokes
the certificate-backed theorem in `Showcase_WithProofs.lean`.
-/

noncomputable section
open Real
namespace PetersenRiesz

abbrev Point := EuclideanSpace ℝ (Fin 4)
abbrev Cloud := Fin 10 → Point

/-- All sites lie on the unit sphere. Collisions are allowed only for negative exponents. -/
def Admissible (s : ℝ) (X : Cloud) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ (0 ≤ s → Function.Injective X)

/-- An orthogonal transformation and a permutation of the ten labels take Y to X. -/
def Congruent (X Y : Cloud) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)), ∀ i, X i = U (Y (σ i))

def pairPotential (s r : ℝ) : ℝ :=
  if s = 0 then -log r else if 0 < s then r ^ (-s) else -(r ^ (-s))

/-- Signed Riesz energy over the 45 unordered pairs, with logarithmic energy at zero. -/
def energy (s : ℝ) (X : Cloud) : ℝ :=
  ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, pairPotential s (dist (X i) (X j))

/-- Vertices of a regular four-simplex centered at the origin. -/
def simplexVertex : Fin 5 → Point :=
  ![!₂[1, 1, 1, -1 / √5], !₂[1, -1, -1, -1 / √5],
    !₂[-1, 1, -1, -1 / √5], !₂[-1, -1, 1, -1 / √5], !₂[0, 0, 0, 4 / √5]]

def edgePoint (i j : Fin 5) : Point :=
  let v := simplexVertex i + simplexVertex j
  (1 / ‖v‖) • v

/-- The Petersen code, obtained by normalizing the ten edge midpoints of the simplex. -/
def P : Cloud :=
  ![edgePoint 0 1, edgePoint 0 2, edgePoint 0 3, edgePoint 0 4, edgePoint 1 2,
    edgePoint 1 3, edgePoint 1 4, edgePoint 2 3, edgePoint 2 4, edgePoint 3 4]

/-- Two regular pentagons in orthogonal coordinate planes. -/
def Q : Cloud := fun k =>
  let θ := 2 * π * (k : ℝ) / 5
  if (k : ℕ) < 5 then !₂[cos θ, sin θ, 0, 0] else !₂[0, 0, cos θ, sin θ]

/-- Energy of the orthogonal pentagons, including its logarithmic value. -/
def pentagonValue (s : ℝ) : ℝ :=
  if s = 0 then -5 * log 5 - (25 / 2) * log 2
  else (if 0 < s then 1 else -1) *
    (10 * ((5 - √5) / 2) ^ (-s / 2) + 25 * (2 : ℝ) ^ (-s / 2) +
      10 * ((5 + √5) / 2) ^ (-s / 2))

def minimumValue (s : ℝ) : ℝ :=
  if s < 2 then pentagonValue s
  else if s = 2 then 45 / 2
  else 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)

/-- The sharp lower bound and every minimizing orbit for each real exponent above −2. -/
theorem riesz_minimizers (s : ℝ) (hs : -2 < s) :
    Admissible s P ∧ Admissible s Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, Admissible s X →
      minimumValue s ≤ energy s X ∧
        (energy s X = minimumValue s ↔
          (2 ≤ s ∧ Congruent X P) ∨ (s ≤ 2 ∧ Congruent X Q)) :=
  Verified.riesz_minimizers s hs

/-- info: 'PetersenRiesz.riesz_minimizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms riesz_minimizers

end PetersenRiesz
