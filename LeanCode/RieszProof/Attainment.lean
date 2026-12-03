import RieszProof.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

noncomputable section
open Finset

namespace Riesz10S3

private theorem pair_le_energy (s : ℝ) (X : Cloud) {i j : Fin 10} (hij : i < j) :
    dist (X i) (X j) ^ (-s) ≤ energy s X :=
  (single_le_sum (f := fun j => dist (X i) (X j) ^ (-s))
    (fun _ _ => Real.rpow_nonneg dist_nonneg _) (mem_Ioi.mpr hij)).trans
    (single_le_sum (f := fun i => ∑ j ∈ Ioi i, dist (X i) (X j) ^ (-s))
      (fun _ _ => sum_nonneg (fun _ _ => Real.rpow_nonneg dist_nonneg _)) (mem_univ i))

private def separatedClouds (ε : ℝ) : Set Cloud :=
  {X | (∀ i, ‖X i‖ = 1) ∧ ∀ i j, i < j → ε ≤ dist (X i) (X j)}

private theorem sphereProduct_compact : IsCompact {X : Cloud | ∀ i, ‖X i‖ = 1} := by
  simpa only [Metric.mem_sphere, dist_zero_right] using
    (isCompact_pi_infinite (fun _ : Fin 10 => isCompact_sphere (0 : Point) 1))

private theorem separated_compact (ε : ℝ) : IsCompact (separatedClouds ε) := by
  apply sphereProduct_compact.inter_right
  change IsClosed {X : Cloud | ∀ (i j : Fin 10), i < j → ε ≤ dist (X i) (X j)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

private theorem energy_continuous_separated (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (energy s) (separatedClouds ε) :=
  continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum (Ioi i) fun j hj =>
    ((continuous_apply i : Continuous (fun X : Cloud => X i)).dist
      (continuous_apply j)).continuousOn.rpow_const fun _ hX =>
        Or.inl (hε.trans_le (hX.2 i j (mem_Ioi.mp hj))).ne'

private theorem sublevel_separated {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    {X : Cloud} (hc : IsConfiguration X) (hX : energy s X ≤ B) :
    X ∈ separatedClouds (B ^ (-s)⁻¹) :=
  ⟨hc.1, fun _ _ hij =>
    (Real.rpow_inv_le_iff_of_neg hB (dist_pos.mpr (hc.2.ne hij.ne)) (neg_lt_zero.mpr hs)).2
      ((pair_le_energy s X hij).trans hX)⟩

private theorem separated_configuration {ε : ℝ} (hε : 0 < ε) {X : Cloud}
    (hX : X ∈ separatedClouds ε) : IsConfiguration X :=
  ⟨hX.1, fun i j h => (lt_trichotomy i j).elim
    (fun hij => False.elim ((dist_pos.mp (hε.trans_le (hX.2 i j hij))) h))
    (fun hij => hij.elim id fun hji => False.elim ((dist_pos.mp (hε.trans_le (hX.2 j i hji))) h.symm))⟩

/-- Attainment over distinct unit points. Separation on the reference sublevel makes
the minimization compact despite the collision singularities. -/
theorem exists_energy_minimizer {s : ℝ} (hs : 0 < s) {Y : Cloud} (hY : IsConfiguration Y) :
    ∃ X : Cloud, IsConfiguration X ∧ ∀ Z : Cloud, IsConfiguration Z → energy s X ≤ energy s Z :=
  let B := energy s Y + 1
  have hn : 0 ≤ energy s Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Real.rpow_nonneg dist_nonneg _
  have hB : 0 < B := add_pos_of_nonneg_of_pos hn zero_lt_one
  have hYB : energy s Y ≤ B := le_add_of_nonneg_right zero_le_one
  have hε := Real.rpow_pos_of_pos hB ((-s)⁻¹)
  have hmem := sublevel_separated hs hB hY hYB
  let ⟨X, hX, hmin⟩ := (separated_compact _).exists_isMinOn ⟨Y, hmem⟩
    (energy_continuous_separated s hε)
  ⟨X, separated_configuration hε hX, fun Z hZ =>
    if hb : energy s Z ≤ B then isMinOn_iff.mp hmin Z (sublevel_separated hs hB hZ hb)
    else (isMinOn_iff.mp hmin Y hmem).trans (hYB.trans (le_of_not_ge hb))⟩

end Riesz10S3
