import Mathlib
import RieszProof.Superharmonic
import Subharmonic.Main

/-!
# The minimal Riesz energies of 10 points on the sphere S³

The signed Riesz energy with the exponent `s` of a configuration of points on the unit sphere `S³`
of `ℝ⁴` is the sum of `φ_s(r)` over all pairs of points, where `r` is the distance of the two
points of a pair, `φ_s(r) = r ^ (-s)` for `s > 0`, `φ_0(r) = -log r`, and `φ_s(r) = -r ^ (-s)` for
`s < 0`. For `s = 2` it is the harmonic energy, the electrostatic energy of unit charges in `ℝ⁴`.

This file states which configurations of 10 points on `S³` minimize this energy, for every real
exponent `s > -2`. Up to orthogonal transformations and relabelling of the points there is exactly
one minimizer for `s ≠ 2`: two regular pentagons on two orthogonal great circles for `-2 < s < 2`,
and the Petersen configuration, which has one point for each of the ten edges of a regular
simplex, for `s > 2`. For `s = 2` these two configurations are the minimizers.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section
open Real

namespace PetersenRiesz

/-! ## Configurations and the signed Riesz energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Ten points of `ℝ⁴`, labelled `0, …, 9`. -/
abbrev Cloud := Fin 10 → Point

/-- The configurations for the exponent `s`: ten points on the unit sphere `S³` of `ℝ⁴`, which
are distinct if `0 ≤ s`. For `s < 0` points may coincide. -/
def Admissible (s : ℝ) (X : Cloud) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ (0 ≤ s → Function.Injective X)

/-- `X` arises from `Y` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that is, of
the orthogonal transformations (rotations and reflections), and `Equiv.Perm (Fin 10)` is the type
of the permutations of the labels `0, …, 9`. -/
def Congruent (X Y : Cloud) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)), ∀ i, X i = U (Y (σ i))

/-- The contribution `φ_s(r)` of a pair of points at the distance `r`: `-log r` for `s = 0`,
`r ^ (-s)` for `s > 0`, and `-r ^ (-s)` for `s < 0`, where `r ^ (-s)` is the real power. -/
def pairPotential (s r : ℝ) : ℝ :=
  if s = 0 then -log r else if 0 < s then r ^ (-s) else -(r ^ (-s))

/-- The signed Riesz energy with the exponent `s`, summed over the 45 unordered pairs of points:
`∑ j ∈ Finset.Ioi i` is the sum over all `j` with `i < j`, and `dist` is the Euclidean distance.
(For `s < 0` two equal points contribute `-0 ^ (-s) = 0`. For `s ≥ 0` the theorem below concerns
configurations of distinct points only.) -/
def energy (s : ℝ) (X : Cloud) : ℝ :=
  ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, pairPotential s (dist (X i) (X j))

/-! ## The Petersen configuration -/

/-- The vertices of a regular simplex of `ℝ⁴` with centre `0`.
Here `!₂[x₁, x₂, x₃, x₄]` is the Euclidean vector with the coordinates `(x₁, x₂, x₃, x₄)`, and
`![x₀, …, x₄]` is the family with the entries `x₀, …, x₄`. -/
def simplexVertex : Fin 5 → Point :=
  ![!₂[1, 1, 1, -1 / √5], !₂[1, -1, -1, -1 / √5],
    !₂[-1, 1, -1, -1 / √5], !₂[-1, -1, 1, -1 / √5], !₂[0, 0, 0, 4 / √5]]

/-- The point of the unit sphere in the direction of the midpoint of the edge `i j` of the
simplex. -/
def edgePoint (i j : Fin 5) : Point :=
  let v := simplexVertex i + simplexVertex j
  (1 / ‖v‖) • v

/-- The Petersen configuration: one point for each of the ten edges of the simplex. Two of its
points have the inner product `-2 / 3` if their edges have no common vertex, and `1 / 6`
otherwise. The 15 pairs of the first kind are the edges of the Petersen graph. -/
def P : Cloud :=
  ![edgePoint 0 1, edgePoint 0 2, edgePoint 0 3, edgePoint 0 4, edgePoint 1 2,
    edgePoint 1 3, edgePoint 1 4, edgePoint 2 3, edgePoint 2 4, edgePoint 3 4]

/-! ## Two orthogonal pentagons -/

/-- Two regular pentagons on two orthogonal great circles: the points `0, …, 4` lie on the unit
circle of the plane of the first two coordinates and the points `5, …, 9` on the unit circle of
the plane of the last two coordinates, at the angles `2 π k / 5`. -/
def Q : Cloud := fun k =>
  let θ := 2 * π * (k : ℝ) / 5
  if (k : ℕ) < 5 then !₂[cos θ, sin θ, 0, 0] else !₂[0, 0, cos θ, sin θ]

/-! ## The minimal energy -/

/-- The energy of the two orthogonal pentagons. Their pairs have the squared distances
`(5 - √5) / 2` (10 pairs), `2` (25 pairs) and `(5 + √5) / 2` (10 pairs). -/
def pentagonValue (s : ℝ) : ℝ :=
  if s = 0 then -5 * log 5 - (25 / 2) * log 2
  else (if 0 < s then 1 else -1) *
    (10 * ((5 - √5) / 2) ^ (-s / 2) + 25 * (2 : ℝ) ^ (-s / 2) +
      10 * ((5 + √5) / 2) ^ (-s / 2))

/-- The minimal energy: the energy of the two pentagons for `s < 2`, the common energy `45 / 2`
of both configurations for `s = 2`, and the energy of the Petersen configuration for `s > 2`,
whose pairs have the squared distances `10 / 3` (15 pairs) and `5 / 3` (30 pairs). -/
def minimumValue (s : ℝ) : ℝ :=
  if s < 2 then pentagonValue s
  else if s = 2 then 45 / 2
  else 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)

/-! ## The theorem in the notation of the proof

The proof in `LeanCode` has its own definitions. Those of `LeanCode/RieszProof/Basic.lean` (the
namespace `Riesz10S3`) and `LeanCode/Subharmonic/Basic.lean` (the namespace `Subharmonic`) agree
with the definitions above after unfolding; Lean checks this where the main theorem is proved
from the theorem of this section. That theorem joins the three cases of the exponent:

* `Subharmonic.pentagons_minimize` (`LeanCode/Subharmonic/Main.lean`) for `-2 < s < 2`;
* `Riesz10S3.riesz_minimizers` (`LeanCode/RieszProof/Superharmonic.lean`) for `s = 2` and `s > 2`,
  stated for ten distinct points with the Riesz energy `∑ dist ^ (-s)`, which equals the signed
  energy for `s > 0` (`energy_positive`). -/

namespace Verified

abbrev Cloud := Riesz10S3.Cloud
abbrev P := Riesz10S3.P
abbrev Q := Riesz10S3.Q
abbrev Congruent := Riesz10S3.Congruent
abbrev Admissible := Subharmonic.Admissible
abbrev energy := Subharmonic.energy

/-- The pentagon value below 2, the common value at 2, and the Petersen value above 2. -/
def minimumValue (s : ℝ) : ℝ :=
  if s < 2 then Subharmonic.minimumValue s
  else if s = 2 then 45 / 2
  else 15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2)

private theorem energy_positive {s : ℝ} (hs : 0 < s) (X : Cloud) :
    energy s X = Riesz10S3.energy s X := by
  simp only [energy, Subharmonic.energy, Subharmonic.pairSum, Subharmonic.pairPotential,
    if_neg hs.ne', if_pos hs, Riesz10S3.energy]

/-- The main theorem in the notation of the proof. -/
theorem riesz_minimizers (s : ℝ) (hs : -2 < s) :
    Admissible s P ∧ Admissible s Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, Admissible s X →
      minimumValue s ≤ energy s X ∧
        (energy s X = minimumValue s ↔
          (2 ≤ s ∧ Congruent X P) ∨ (s ≤ 2 ∧ Congruent X Q)) :=
  let h := Riesz10S3.riesz_minimizers
  ⟨⟨h.1.1, fun _ => h.1.2⟩, Subharmonic.admissible_Q s, h.2.2.1, fun X hX =>
    if hlo : s < 2 then by
      simpa only [minimumValue, if_pos hlo, not_le.mpr hlo, hlo.le, false_and,
        true_and, false_or] using (Subharmonic.pentagons_minimize s hs hlo X hX).2.2
    else if heq : s = 2 then by
      subst s
      simpa only [minimumValue, lt_irrefl, if_false, if_true, le_refl, true_and,
        energy_positive (by norm_num : (0 : ℝ) < 2)] using
        h.2.2.2.2 X ⟨hX.1, hX.2 (by norm_num)⟩
    else
      have hhi : 2 < s := lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm heq)
      have hpos : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hhi
      by
        simpa only [minimumValue, if_neg hlo, if_neg heq, hhi.le, true_and,
          not_le.mpr hhi, false_and, or_false, energy_positive hpos] using
          h.2.2.2.1 s hhi X ⟨hX.1, hX.2 hpos.le⟩⟩

end Verified

/-! ## The main theorem -/

/-- **The minimal Riesz energies of 10 points on `S³`.** Let `s > -2`. Here `energy s` is the
signed Riesz energy with the exponent `s`, `P` is the Petersen configuration and `Q` consists of
the two orthogonal pentagons.

* `P` and `Q` are configurations for `s`, and `P` does not arise from `Q` by an orthogonal
  transformation and a relabelling of the points.
* Every configuration `X` for `s` satisfies `minimumValue s ≤ energy s X`.
* Equality holds exactly when `s ≥ 2` and `X` arises from `P`, or `s ≤ 2` and `X` arises from
  `Q`, by an orthogonal transformation and a relabelling of the points. -/
theorem riesz_minimizers (s : ℝ) (hs : -2 < s) :
    Admissible s P ∧ Admissible s Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, Admissible s X →
      minimumValue s ≤ energy s X ∧
        (energy s X = minimumValue s ↔
          (2 ≤ s ∧ Congruent X P) ∨ (s ≤ 2 ∧ Congruent X Q)) :=
  -- The definitions of this file unfold to those of the proof.
  Verified.riesz_minimizers s hs

/-- info: 'PetersenRiesz.riesz_minimizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms riesz_minimizers

end PetersenRiesz
