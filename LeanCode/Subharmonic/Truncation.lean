import Subharmonic.Series
import Subharmonic.Normalization
import Subharmonic.Moments

/-! Summing the competing-edge truncations and restoring the signed chordal
energy closes the ordinary-cell comparison for every interior exponent. -/
noncomputable section
namespace Subharmonic
open Finset

private theorem normalized_energy_strict {s : ℝ} {X : Cloud} (hx : Admissible s X)
    (h : 0 < delta X (Series.f (s/2))) : energy s Q < energy s X := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hp : s/2 ≠ 0 := by linarith
    have hlin : delta X (fun v => -((1-v)^(-s/2))) = -(s/2) * delta X (Series.f (s/2)) := by
      simp only [delta_edges, Finset.mul_sum, Series.f, if_neg hp, neg_div]
      refine sum_congr rfl fun e _ => ?_
      field_simp [hs.ne]
      ring
    exact sub_pos.mp ((energy_gap_neg_power hs hx.1).symm ▸ hlin.symm ▸
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (by linarith) h))
  · have heq : Series.f 0 = fun v => -Real.log (1-v) := funext fun v => by simp [Series.f]
    have hlog : 0 < delta X (fun v => -Real.log (1-v)) := by simpa only [zero_div, heq] using h
    exact sub_pos.mp ((energy_gap_log hx).symm ▸ mul_pos (by norm_num) hlog)
  · have hp : s/2 ≠ 0 := by linarith
    have hlin : delta X (fun v => (1-v)^(-s/2)) = (s/2) * delta X (Series.f (s/2)) := by
      simp only [delta_edges, Finset.mul_sum, Series.f, if_neg hp, neg_div]
      refine sum_congr rfl fun e _ => ?_
      field_simp [hs.ne']
      ring
    exact sub_pos.mp ((energy_gap_pos_power hs hx.1).symm ▸ hlin.symm ▸
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (by linarith) h))

/-- The finite ordinary-cell gain dominates the entire power-series tail. -/
theorem ordinary_strict_of_truncation {s : ℝ} {X : Cloud}
    (hs : -2 < s) (hs' : s < 2) (hx : Admissible s X) (hc : Capped X)
    (hwin : 45 * (3*(2/3)^48) <
      delta X (fun v => v + Series.partialSum ((1+s/2)/2) v)) :
    energy s Q < energy s X := by
  let p := s/2
  let b := (1+p)/2
  let eps : ℝ := 3*(2/3)^48
  have hp : -1 ≤ p := by dsimp [p]; linarith
  have hp' : p ≤ 1 := by dsimp [p]; linarith
  have hb : 0 < b := by dsimp [p, b]; linarith
  have hb' : b ≤ 1 := by dsimp [b]; linarith
  have first : 0 ≤ delta X id := by
    have h := moment_one hx.1
    simp only [pow_one] at h
    exact h ▸ div_nonneg (sq_nonneg _) (by norm_num)
  have bound (e : Edge) :
      (1-b)*(edgeZ X e - edgeZ Q e) + b*((edgeZ X e + Series.partialSum b (edgeZ X e)) -
        (edgeZ Q e + Series.partialSum b (edgeZ Q e)) - eps) ≤
      Series.f p (edgeZ X e) - Series.f p (edgeZ Q e) := by
    have lower := Series.lower hp hp' (edgeZ_bounds hx.1 e).1
      (lt_trans (hc _ _ (edge_lt e).ne) (by norm_num : (3:ℝ)/4 < 1))
    have upper := Series.upper hp hp' (edgeZ_bounds (admissible_Q s).1 e).1 (edgeZ_Q_le e)
    change edgeZ X e + b * Series.partialSum b (edgeZ X e) ≤ _ at lower
    change _ ≤ edgeZ Q e + b * Series.partialSum b (edgeZ Q e) + b*eps at upper
    linarith only [lower, upper]
  have cardEdge : Fintype.card Edge = 45 := by decide +kernel
  have sumBound := sum_le_sum (s := univ) (fun e _ => bound e)
  have hgain : 0 < (1-b)*delta X id + b*(delta X (fun v => v + Series.partialSum b v) - 45*eps) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb') first) (mul_pos hb (sub_pos.mpr hwin))
  have hnorm : 0 < delta X (Series.f p) := by
    simp only [delta_edges, id] at hgain ⊢
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, cardEdge,
      nsmul_eq_mul, Nat.cast_ofNat] at sumBound hgain ⊢
    linarith only [hgain, sumBound]
  exact normalized_energy_strict hx hnorm

end Subharmonic
