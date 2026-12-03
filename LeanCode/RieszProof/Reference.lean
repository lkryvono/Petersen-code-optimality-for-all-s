import RieszProof.Basic
import S3N10.Config
import Mathlib.Tactic

/-!
# Distances of the Petersen reference configuration

The coordinate normalization through `coords_P` follows the bundled harmonic
project's `Showcase_WithProofs.lean`, where this coordinate bridge is private.
-/

noncomputable section

namespace Riesz10S3
open Real

/-- The coordinates of the vertices of the simplex, with `t` for `1 / √5`. -/
private def simplexT (t : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![1, 1, 1, -t], ![1, -1, -1, -t], ![-1, 1, -1, -t], ![-1, -1, 1, -t], ![0, 0, 0, 4 * t]]

private theorem simplexVertex_eq (a : Fin 5) :
    (simplexVertex a).ofLp = simplexT (1 / √5) a := by
  funext k
  fin_cases a <;> fin_cases k <;> simp [simplexVertex, simplexT] <;> ring

/-- The ten edges of the simplex, in the order of the points of `P`. -/
private def edgeOf : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private theorem P_eq (n : Fin 10) : P n = edgePoint (edgeOf n).1 (edgeOf n).2 := by
  fin_cases n <;> rfl

/-- The coordinates of `S3N10.Pstar`, with `α` for `√(5 / 6)` and `γ` for `√(1 / 6)`. -/
private def petersenT (α γ : ℝ) : Fin 10 → Fin 4 → ℝ :=
  ![![α, 0, 0, -γ], ![0, α, 0, -γ], ![0, 0, α, -γ], ![α / 2, α / 2, α / 2, 3 * γ / 2],
    ![0, 0, -α, -γ], ![0, -α, 0, -γ], ![α / 2, -α / 2, -α / 2, 3 * γ / 2], ![-α, 0, 0, -γ],
    ![-α / 2, α / 2, -α / 2, 3 * γ / 2], ![-α / 2, -α / 2, α / 2, 3 * γ / 2]]

private theorem Pstar_eq : S3N10.Pstar = petersenT √(5 / 6) √(1 / 6) := rfl

/-- The squared norm of the sum of the two vertices of an edge. -/
private theorem norm_edge_sq (t : ℝ) (ht : t ^ 2 = 1 / 5) (n : Fin 10) :
    ∑ k, (simplexT t (edgeOf n).1 k + simplexT t (edgeOf n).2 k) ^ 2 = 24 / 5 := by
  fin_cases n <;> simp [simplexT, edgeOf, Fin.sum_univ_four] <;> linarith

/-- The sum of the two vertices of an edge, multiplied by `α / 2`. -/
private theorem edge_coord (α t : ℝ) (n : Fin 10) (k : Fin 4) :
    α / 2 * (simplexT t (edgeOf n).1 k + simplexT t (edgeOf n).2 k)
      = petersenT α (α * t) n k := by
  fin_cases n <;> fin_cases k <;> simp [simplexT, edgeOf, petersenT] <;> ring

private theorem sqrt_mul_sqrt_edge : √(24 / 5 : ℝ) * √(5 / 6) = 2 := by
  rw [← Real.sqrt_mul (by norm_num), show (24 / 5 : ℝ) * (5 / 6) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The configuration `P` is the configuration `S3N10.Pstar` of the proof. -/
theorem coords_P : (fun i => (P i).ofLp) = S3N10.Pstar := by
  have ht : (1 / √5 : ℝ) ^ 2 = 1 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have h56 : (√(5 / 6) : ℝ) = √5 * √(1 / 6) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num
  have hγ : (√(1 / 6) : ℝ) = √(5 / 6) * (1 / √5) := by
    rw [h56]
    field_simp
  funext n k
  -- the norm of the sum of the two vertices of the edge
  have hsq : ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ ^ 2 = 24 / 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← norm_edge_sq (1 / √5) ht n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← simplexVertex_eq, ← simplexVertex_eq]
    rfl
  have hn : ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ = √(24 / 5) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hinv : 1 / ‖simplexVertex (edgeOf n).1 + simplexVertex (edgeOf n).2‖ = √(5 / 6) / 2 := by
    rw [hn, div_eq_iff (by positivity)]
    linear_combination (-1 / 2 : ℝ) * sqrt_mul_sqrt_edge
  -- the coordinates
  show (P n).ofLp k = S3N10.Pstar n k
  rw [P_eq, Pstar_eq, hγ, ← edge_coord, ← simplexVertex_eq, ← simplexVertex_eq]
  dsimp only [edgePoint]
  rw [hinv]
  rfl

theorem dist_sq_P {i j : Fin 10} (hij : i ≠ j) :
    dist (P i) (P j) ^ 2 = if S3N10.gadj S3N10.petersenCode i j then 10 / 3 else 5 / 3 := by
  have hP : P = S3N10.pt S3N10.Pstar := congrArg S3N10.pt coords_P
  rw [hP, dist_eq_norm, S3N10.norm_pt_sub_sq,
    S3N10.sq_dist_of_unit _ _ (S3N10.onSphere_Pstar i) (S3N10.onSphere_Pstar j),
    S3N10.dot_Pstar, S3N10.gP, if_neg hij]
  split <;> norm_num

private theorem petersen_pair_sum (a b : ℝ) :
    (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i,
      if S3N10.gadj S3N10.petersenCode i j then a else b) = 15 * a + 30 * b := by
  have h₁ : (∑ i : Fin 10, ((Finset.Ioi i).filter
      fun j : Fin 10 => S3N10.gadj S3N10.petersenCode i j).card) = 15 := by decide +kernel
  have h₂ : (∑ i : Fin 10, ((Finset.Ioi i).filter
      fun j : Fin 10 => ¬ S3N10.gadj S3N10.petersenCode i j).card) = 30 := by decide +kernel
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Nat.cast_sum, h₁, h₂, Nat.cast_ofNat]

/-- The two squared distances occur with multiplicities 15 and 30. -/
theorem energy_P (s : ℝ) : energy s P =
    15 * (10 / 3 : ℝ) ^ (-s / 2) + 30 * (5 / 3 : ℝ) ^ (-s / 2) := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
    (petersen_pair_sum _ _)
  calc
    _ = (dist (P i) (P j) ^ 2) ^ (-s / 2) := by
      rw [← Real.rpow_natCast_mul dist_nonneg]
      congr 1
      ring
    _ = _ := by rw [dist_sq_P (Finset.mem_Ioi.mp hj).ne]; split <;> rfl


theorem double_energy (s : ℝ) (hs : s ≠ 0) (X : Cloud) :
    (∑ i, ∑ j, dist (X i) (X j) ^ (-s)) = 2 * energy s X := by
  simpa only [energy, Finset.filter_lt_eq_Ioi] using
    S3N10.sum_all_eq (fun i j => dist (X i) (X j) ^ (-s))
      (fun i j => by rw [dist_comm])
      (fun i => by rw [dist_self, Real.zero_rpow (neg_ne_zero.mpr hs)])

theorem energy_eq_of_congruent {X Y : Cloud} (s : ℝ) (hs : s ≠ 0)
    (h : Congruent X Y) : energy s X = energy s Y := by
  obtain ⟨U, σ, hX⟩ := h
  have hd : ∀ i j, dist (X i) (X j) = dist (Y (σ i)) (Y (σ j)) :=
    fun i j => by rw [hX i, hX j, U.dist_map]
  have hsum : (∑ i, ∑ j, dist (X i) (X j) ^ (-s)) =
      ∑ i, ∑ j, dist (Y i) (Y j) ^ (-s) := calc
    _ = ∑ i, ∑ j, dist (Y (σ i)) (Y (σ j)) ^ (-s) := by simp only [hd]
    _ = ∑ i, ∑ j, dist (Y (σ i)) (Y j) ^ (-s) :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => dist (Y (σ i)) (Y j) ^ (-s))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, dist (Y i) (Y j) ^ (-s))
  linarith [double_energy s hs X, double_energy s hs Y]

end Riesz10S3
