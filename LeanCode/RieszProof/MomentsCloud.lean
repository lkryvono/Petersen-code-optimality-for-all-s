import RieszProof.Geometry
import RieszProof.Moments
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The Hermite comparisons with the geometric definitions of the energy,
centroid and frame operator. -/
noncomputable section
namespace Riesz10S3.Moments

abbrev EdgeIndex := (_ : Fin 10) × Fin 10

def edges : Finset EdgeIndex := Finset.univ.sigma Finset.Ioi

theorem edges_card : edges.card = 45 := by decide

def shiftedDot (X : Cloud) (e : EdgeIndex) : ℝ := 3*(1 + inner ℝ (X e.1) (X e.2))

private theorem edge_dist_sq {X : Cloud} (hX : IsConfiguration X) (e : EdgeIndex) :
    (dist (X e.1) (X e.2))^2 = 2 - 2*inner ℝ (X e.1) (X e.2) := by
  rw [dist_eq_norm, norm_sub_sq_real, hX.1, hX.1]
  ring

theorem shiftedDot_lt_six {X : Cloud} (hX : IsConfiguration X) {e : EdgeIndex} (he : e ∈ edges) :
    shiftedDot X e < 6 := by
  have hne : X e.1 ≠ X e.2 := hX.2.ne (Finset.mem_Ioi.mp (Finset.mem_sigma.mp he).2).ne
  unfold shiftedDot
  nlinarith only [edge_dist_sq hX e, sq_pos_of_pos (dist_pos.mpr hne)]

private theorem sum_v {X : Cloud} (hX : IsConfiguration X) :
    (∑ e ∈ edges, v (shiftedDot X e)) - 30 = 3/5 * centroidSq X := by
  have hv (e : EdgeIndex) : v (shiftedDot X e) = 4/5 + (6/5)*inner ℝ (X e.1) (X e.2) := by
    unfold v shiftedDot
    ring
  simp only [hv, Finset.sum_add_distrib, Finset.sum_const, edges_card, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum]
  rw [edges, Finset.sum_sigma, sum_pair_inner hX]
  ring

private theorem pairEnergy (p : ℝ) {X : Cloud} (hX : IsConfiguration X) (e : EdgeIndex) :
    (3/10 : ℝ)^p * f p (shiftedDot X e) = dist (X e.1) (X e.2) ^ (-(2*p)) := by
  have hdist := edge_dist_sq hX e
  have hd : 6 - shiftedDot X e = (3/2)*(dist (X e.1) (X e.2))^2 := by
    unfold shiftedDot
    linarith only [hdist]
  rw [f, hd, ← Real.mul_rpow (by norm_num) (by positivity), show -(2*p) = 2*(-p) by ring,
    Real.rpow_mul dist_nonneg, Real.rpow_two, Real.rpow_neg (sq_nonneg _), ← Real.inv_rpow (sq_nonneg _)]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem energy_eq_pair_sum (p : ℝ) {X : Cloud} (hX : IsConfiguration X) :
    energy (2*p) X = (3/10:ℝ)^p * ∑ e ∈ edges, f p (shiftedDot X e) := by
  rw [Finset.mul_sum]
  simp only [pairEnergy p hX, edges, Finset.sum_sigma, energy]

def harmonicGap (X : Cloud) : ℝ := energy 2 X - 45/2
def gap (p : ℝ) (X : Cloud) : ℝ := (∑ e ∈ edges, f p (shiftedDot X e)) - 15 - 30*2^p
def powerGap (n : ℕ) (X : Cloud) : ℝ := (∑ e ∈ edges, (shiftedDot X e)^n) - 15 - 30*(7/2:ℝ)^n

/-- Exact mixed comparison for the actual cloud. -/
theorem mixedCloud (p : ℝ) {X : Cloud} (hX : IsConfiguration X) :
    gap p X = lam p * powerGap 7 X + h p * harmonicGap X - d p * centroidSq X +
      ∑ e ∈ edges, L (shiftedDot X e)/(6-shiftedDot X e) *
        (K p (shiftedDot X e) - lam p * B (shiftedDot X e)) := by
  have henergy := energy_eq_pair_sum 1 hX
  norm_num [f] at henergy
  exact mixedIdentity edges (shiftedDot X) p _ _ edges_card
    (fun _ he => (shiftedDot_lt_six hX he).ne) (by unfold harmonicGap; linarith) (sum_v hX)

/-- Applying the normalized middle comparison to a cloud requires only its
centroid budget and the two certified parameter signs. -/
theorem middleCloud (p : ℝ) {X : Cloud} (hX : IsConfiguration X)
    (hd : 0 ≤ d p) (hh : 0 < h' p)
    (hcentroid : centroidSq X ≤ 12 * harmonicGap X + (5/12) * ∑ e ∈ edges, j (shiftedDot X e)) :
    harmonicGap X + (lam p / h' p) * powerGap 7 X +
      ∑ e ∈ edges, phi p (shiftedDot X e) / h' p ≤ gap p X / h' p :=
  middleComparison edges (shiftedDot X) p _ _ _ _ (fun _ he => shiftedDot_lt_six hX he)
    hd hh hcentroid (mixedCloud p hX)

end Riesz10S3.Moments
