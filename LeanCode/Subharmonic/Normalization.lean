import Subharmonic.Edges
import Subharmonic.Reference

namespace Subharmonic
noncomputable section
open Finset

theorem edgeZ_Q_contact (e : Edge) :
    edgeZ Q e = (3+Real.sqrt 5)/8 ∨ edgeZ Q e = 1/2 ∨ edgeZ Q e = (3-Real.sqrt 5)/8 := by
  have hn : ∀ i j : Fin 10, i < j → Nat.blt i 5 = Nat.blt j 5 →
      (i.val+10-j.val)%5 ≠ 0 := by decide +kernel
  unfold edgeZ z
  rw [Q_eq_pt, S3N10.inner_pt, S3N10.dot_Qstar, S3N10.gQ]
  split_ifs with h hzero hneigh
  · exact False.elim (hn _ _ (edge_lt e) h hzero)
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inr (Or.inl (by norm_num))

theorem edgeZ_Q_le (e : Edge) : edgeZ Q e ≤ 2/3 := by
  rcases edgeZ_Q_contact e with h | h | h <;> rw [h] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

theorem power_normalize {X : Cloud} (hx : UnitCloud X) (s : ℝ) (e : Edge) :
    dist (X e.val.1) (X e.val.2) ^ (-s) =
      (4:ℝ) ^ (-s/2) * (1-edgeZ X e) ^ (-s/2) := by
  rw [← Real.mul_rpow (by norm_num) (sub_nonneg.mpr (edgeZ_bounds hx e).2),
    ← dist_sq_eq_four hx e, ← Real.rpow_natCast_mul dist_nonneg]
  congr 1
  ring

theorem log_normalize {X : Cloud} (hx : UnitCloud X) (hi : Function.Injective X) (e : Edge) :
    -(Real.log (dist (X e.val.1) (X e.val.2))) =
      -(Real.log 4)/2 - Real.log (1-edgeZ X e)/2 := by
  have h := congrArg Real.log (dist_sq_eq_four hx e)
  rw [Real.log_pow, Real.log_mul (by norm_num) (sub_pos.mpr (edgeZ_lt_one hx hi e)).ne'] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem energy_gap_pos_power {s : ℝ} (hs : 0 < s) {X : Cloud} (hx : UnitCloud X) :
    energy s X - energy s Q = (4:ℝ)^(-s/2) * delta X (fun v => (1-v)^(-s/2)) := by
  simp only [energy, pairSum_edges, pairPotential, if_neg hs.ne', if_pos hs,
    power_normalize hx, power_normalize (admissible_Q s).1, delta_edges,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

theorem energy_gap_neg_power {s : ℝ} (hs : s < 0) {X : Cloud} (hx : UnitCloud X) :
    energy s X - energy s Q = (4:ℝ)^(-s/2) * delta X (fun v => -((1-v)^(-s/2))) := by
  simp only [energy, pairSum_edges, pairPotential, if_neg hs.ne, if_neg hs.not_gt,
    power_normalize hx, power_normalize (admissible_Q s).1, delta_edges,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_neg]

theorem energy_gap_log {X : Cloud} (hx : Admissible 0 X) :
    energy 0 X - energy 0 Q = (1/2) * delta X (fun v => -Real.log (1-v)) := by
  simp only [energy, pairSum_edges, pairPotential, if_true,
    log_normalize hx.1 (hx.2 le_rfl), log_normalize (admissible_Q 0).1 ((admissible_Q 0).2 le_rfl),
    delta_edges, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

end
end Subharmonic
