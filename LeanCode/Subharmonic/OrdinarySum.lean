import Subharmonic.Edges
import Subharmonic.OrdinaryEval

namespace Subharmonic.Ordinary
open Finset
noncomputable section

theorem edge_count : Fintype.card Edge = 45 := by decide +kernel

theorem sum_w {X : Cloud} (hu : UnitCloud X) :
    ∑ e : Edge, w (edgeZ X e) = S3N10.energyE X := by
  have eqn (e : Edge) : w (edgeZ X e) = 1 / ‖X e.val.1 - X e.val.2‖ ^ 2 := by
    rw [← dist_eq_norm, dist_sq_eq_four hu e]; rfl
  simp_rw [eqn]
  exact (pairSum_edges (fun i j => 1 / ‖X i-X j‖^2)).symm.trans
    (by simp [pairSum, S3N10.energyE, filter_lt_eq_Ioi])

theorem sum_h {X : Cloud} (hu : UnitCloud X) :
    ∑ e : Edge, (w (edgeZ X e) - 1/2) = H X := by
  rw [sum_sub_distrib, sum_w hu, sum_const, card_univ, edge_count]
  norm_num [H]

theorem pointwise (i : ℕ) (r : List ℤ) (z : ℝ)
    (hres : 0 < value (residual i r) z) (hz : z < 1) :
    value (priced r) z + (price r 18 : ℝ)*(w z-1/2) + (price r 19 : ℝ)
        < value (objective i) z := by
  rw [value_residual] at hres
  have hpos : 0 < 1-z := sub_pos.mpr hz
  apply (mul_lt_mul_iff_right₀ hpos).mp
  unfold w
  field_simp [hpos.ne'] at *
  nlinarith

theorem sum_priced {X : Cloud} (r : List ℤ)
    (h₆ : 0 ≤ zSum X (fun z => z^6 - (refMean 6 : ℝ)))
    (h₁ : 0 ≤ zSum X (fun z => (2*z-1)+1/9))
    (h₂ : 0 ≤ zSum X (fun z => (4*(2*z-1)^2-1)/3+1/9))
    (h₃ : 0 ≤ zSum X (fun z => 2*(2*z-1)^3-(2*z-1)+1/9))
    (hprice : 0 ≤ price r 3 ∧ 0 ≤ price r 4 ∧ 0 ≤ price r 5 ∧ 0 ≤ price r 6) :
    0 ≤ ∑ e : Edge, value (priced r) (edgeZ X e) := by
  simp only [zSum, pairSum_edges, sum_add_distrib] at h₆ h₁ h₂ h₃
  simp only [value_priced, sum_add_distrib, ← mul_sum]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by exact_mod_cast hprice.1) h₆)
    (mul_nonneg (by exact_mod_cast hprice.2.1) h₁))
    (mul_nonneg (by exact_mod_cast hprice.2.2.1) h₂))
    (mul_nonneg (by exact_mod_cast hprice.2.2.2) h₃)

theorem mode_sum_of_residual {X : Cloud} (hu : UnitCloud X) (hc : Capped X)
    (hH : 9/20000 ≤ H X) (i : ℕ) (r : List ℤ)
    (hres : ∀ z : ℝ, 0 ≤ z → z ≤ 3/4 → 0 < value (residual i r) z)
    (hsum : 0 ≤ ∑ e : Edge, value (priced r) (edgeZ X e))
    (heta : 0 ≤ price r 18) (hg : 0 < gain r) :
    0 < zSum X (value (objective i)) := by
  have hgain := (Rat.cast_pos (K := ℝ)).mpr hg
  push_cast [gain] at hgain
  have hE := mul_le_mul_of_nonneg_left hH (show 0 ≤ (price r 18 : ℝ) by exact_mod_cast heta)
  have hs := Finset.sum_le_sum (s := (univ : Finset Edge)) (fun e _ =>
    (pointwise i r _ (hres _ (edgeZ_bounds hu e).1 (hc _ _ (edge_lt e).ne).le)
      (lt_trans (hc _ _ (edge_lt e).ne) (by norm_num))).le)
  simp only [sum_add_distrib, ← mul_sum, sum_h hu, sum_const, card_univ, edge_count,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  simpa only [zSum, pairSum_edges, edgeZ] using
    (show 0 < ∑ e : Edge, value (objective i) (edgeZ X e) by linarith)

end
end Subharmonic.Ordinary
