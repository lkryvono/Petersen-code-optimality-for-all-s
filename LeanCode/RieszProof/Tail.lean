import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar and interpolation estimates for Appendix C of the Riesz proof. -/

noncomputable section

namespace Riesz10S3.Tail

open Real

/-- Value of the residual at the second nonzero contact, after quadratic interpolation. -/
def V (p : ℝ) : ℝ := 2 ^ p - (25 * (5 / 6 : ℝ) ^ p + 7 * p - 21) / 4

/-- Derivative of the same residual at that contact. -/
def W (p : ℝ) : ℝ := (2 * p / 5) * 2 ^ p - 5 * (5 / 6 : ℝ) ^ p + 5 - 6 * p / 5

private def excess (p : ℝ) : ℝ :=
  (2 * p / 5 - 403 / 200) * 2 ^ p + (243 / 32) * (5 / 6 : ℝ) ^ p +
    (1861 / 800) * p + (5 - 21 * 403 / 800)

private theorem excess_eq (p : ℝ) : excess p = W p - 403 / 200 * V p := by
  unfold excess W V
  ring

/-- Any weak competitor satisfying the bridge estimates has zero harmonic slack
and zero scalar slack. This is the last inequality of Appendix C.1. -/
theorem bridge_equality {C H J G : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hC : C ≤ 13 * H + 0.6 * J) (hG : 9 * H + 0.45 * J - 0.65 * C ≤ G)
    (hweak : G ≤ 0) : H = 0 ∧ J = 0 := by
  constructor <;> linarith

private theorem log_five_sixths_lower : -(1 / 5 : ℝ) ≤ log (5 / 6 : ℝ) := by
  convert one_sub_inv_le_log_of_pos (show 0 < (5 / 6 : ℝ) by norm_num) using 1
  norm_num

private theorem derivative_sign (p : ℝ) (hp : 15 / 4 ≤ p) :
    0 < (2 / 5 + (2 * p / 5 - 403 / 200) * log 2) * 2 ^ p +
      243 / 32 * (5 / 6 : ℝ) ^ p * log (5 / 6) + 1861 / 800 := by
  nlinarith only [
    mul_nonneg (sub_nonneg.mpr hp) (log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)),
    log_two_lt_d9,
    mul_pos (show 0 < (2 / 5 + (2 * p / 5 - 403 / 200) * log 2 : ℝ) by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)),
        log_two_lt_d9]) (rpow_pos_of_pos (show 0 < (2 : ℝ) by norm_num) p),
    mul_nonneg (rpow_nonneg (show 0 ≤ (5 / 6 : ℝ) by norm_num) p)
      (show 0 ≤ log (5 / 6) + 1 / 5 by linarith only [log_five_sixths_lower]),
    rpow_le_one (show 0 ≤ (5 / 6 : ℝ) by norm_num) (by norm_num) (show 0 ≤ p by linarith)]

private theorem hasDerivAt_excess (p : ℝ) : HasDerivAt excess
    ((2 / 5 + (2 * p / 5 - 403 / 200) * log 2) * 2 ^ p +
      243 / 32 * (5 / 6 : ℝ) ^ p * log (5 / 6) + 1861 / 800) p := by
  apply ((((((((hasDerivAt_id p).const_mul 2).div_const 5).sub_const (403 / 200)).mul
      (hasStrictDerivAt_const_rpow (show (0 : ℝ) < 2 by norm_num) p).hasDerivAt).add
      ((hasStrictDerivAt_const_rpow (show 0 < (5 / 6 : ℝ) by norm_num) p).hasDerivAt.const_mul
        (243 / 32))).add ((hasDerivAt_id p).const_mul (1861 / 800))).add_const
      (5 - 21 * 403 / 800)).congr_deriv
  simp only [id_eq]; ring

private theorem excess_mono : MonotoneOn excess (Set.Ici (15 / 4 : ℝ)) :=
  (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun p _ => (hasDerivAt_excess p).continuousAt.continuousWithinAt)
    (fun p _ => (hasDerivAt_excess p).hasDerivWithinAt)
    (fun p hp => derivative_sign p (interior_subset hp))).monotoneOn

/-- The finite residual comparison at the left endpoint propagates to every
exponent on the half-line by monotonicity of the explicit excess. -/
theorem residual_bound_on_tail (hbase : 0 < W (15 / 4) - 403 / 200 * V (15 / 4))
    {p : ℝ} (hp : 15 / 4 ≤ p) : 0 < W p - 403 / 200 * V p := by
  simpa only [excess_eq] using (show 0 < excess (15 / 4) from (excess_eq _).symm ▸ hbase).trans_le
    (excess_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp)

private theorem two_pow_shift (p : ℝ) : (2 : ℝ) ^ p = 8 * exp (log 2 * (p - 3)) := calc
  _ = (2 : ℝ) ^ ((3 : ℝ) + (p - 3)) := by rw [show (3 : ℝ) + (p - 3) = p by ring]
  _ = _ := by rw [rpow_add (by norm_num), rpow_def_of_pos (by norm_num) (p - 3)]; norm_num

theorem residual_value_pos {p : ℝ} (hp : 15 / 4 ≤ p) : 0 < V p := by
  have ht := add_one_le_exp (log 2 * (p - 3))
  unfold V
  nlinarith only [hp, ht, two_pow_shift p,
    mul_nonneg (show 0 ≤ p - 3 by linarith) (show 0 ≤ log 2 - 1/2 by linarith only [log_two_gt_d9]),
    rpow_le_one (show 0 ≤ (5 / 6 : ℝ) by norm_num) (by norm_num) (show 0 ≤ p by linarith)]

private abbrev contact : ℝ := 7 / 2

/-- The value and the scaled derivative of the interpolation basis at 7/2. -/
def basisValue (j : ℕ) : ℝ := contact ^ j - (j - 1 : ℝ) * contact ^ 2 + (j - 2 : ℝ) * contact

def basisSlope (j : ℕ) : ℝ :=
  ((j : ℝ) * contact ^ j - 2 * (j - 1 : ℝ) * contact ^ 2 + (j - 2 : ℝ) * contact) /
    (contact * basisValue j)

private theorem power_growth {j : ℕ} (hj : 7 ≤ j) :
    contact ^ 2 * ((j : ℝ) - 1) ^ 2 < contact ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [contact]
  | succ j hj ih =>
    rw [pow_succ contact j, Nat.cast_succ]
    unfold contact at ih ⊢
    nlinarith only [ih, sq_nonneg ((j : ℝ) - 7), (show (7 : ℝ) ≤ j by exact_mod_cast hj)]

theorem basisValue_lower {j : ℕ} (hj : 7 ≤ j) : contact ^ j / 2 < basisValue j := by
  have h := power_growth hj
  unfold basisValue contact at *
  nlinarith only [h, sq_nonneg ((j : ℝ) - 7), (show (7 : ℝ) ≤ j by exact_mod_cast hj)]

theorem basisSlope_bounds {j : ℕ} (hj : 7 ≤ j) :
    (j : ℝ) / contact < basisSlope j ∧ basisSlope j < (j + 1 : ℝ) / contact := by
  have hV : 0 < basisValue j := lt_trans (by positivity) (basisValue_lower hj)
  have hc : 0 < contact := by norm_num [contact]
  unfold basisSlope
  constructor
  · apply (div_lt_div_iff₀ hc (mul_pos hc hV)).mpr
    unfold basisValue contact
    nlinarith only [sq_nonneg ((j : ℝ) - 7), (show (7 : ℝ) ≤ j by exact_mod_cast hj)]
  · apply (div_lt_div_iff₀ (mul_pos hc hV) hc).mpr
    have h := power_growth hj
    unfold basisValue contact at *
    nlinarith only [h, sq_nonneg ((j : ℝ) - 7), (show (7 : ℝ) ≤ j by exact_mod_cast hj)]

private theorem find_bracket {q : ℝ} (hseven : basisSlope 7 < q) :
    ∃ k : ℕ, 7 ≤ k ∧ basisSlope k ≤ q ∧ q < basisSlope (k + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (q * contact)
  have h : ∃ n : ℕ, q < basisSlope (7 + n) :=
    ⟨m, lt_trans ((lt_div_iff₀ (show 0 < contact by norm_num [contact])).2
      (by push_cast; linarith)) (basisSlope_bounds (j := 7 + m) (by omega)).1⟩
  have hn := Nat.find_spec h
  cases he : Nat.find h with
  | zero => simp [he] at hn; exact False.elim (lt_asymm hseven hn)
  | succ n => exact ⟨7 + n, by omega, le_of_not_gt (Nat.find_min h (show n < Nat.find h by omega)),
      by simpa [he, Nat.add_assoc] using hn⟩

/-- The certified endpoint bound selects two consecutive powers for every
exponent in the unbounded half-line. -/
theorem tail_bracketing (hbase : 0 < W (15 / 4) - 403 / 200 * V (15 / 4))
    {p : ℝ} (hp : 15 / 4 ≤ p) :
    ∃ k : ℕ, 7 ≤ k ∧ basisSlope k ≤ W p / V p ∧ W p / V p < basisSlope (k + 1) := by
  apply find_bracket
  exact lt_trans (show basisSlope 7 < 403 / 200 by norm_num [basisSlope, basisValue, contact])
    ((lt_div_iff₀ (residual_value_pos hp)).2 (by linarith only [residual_bound_on_tail hbase hp]))

private theorem interpolation_weights {v w a b s t : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hb : 0 < b) (hs : s ≤ w / v) (ht : w / v < t) :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ D * a + E * b = v ∧ D * a * s + E * b * t = w := by
  have hst := sub_pos.mpr (lt_of_le_of_lt hs ht)
  refine ⟨(t * v - w) / ((t - s) * a), (w - s * v) / ((t - s) * b),
    div_nonneg (sub_nonneg.mpr ((div_lt_iff₀ hv).1 ht).le) (mul_pos hst ha).le,
    div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hv).1 hs)) (mul_pos hst hb).le, ?_, ?_⟩
  all_goals field_simp [hst.ne', ha.ne', hb.ne']; ring

/-- The two highest coefficients match both the value and derivative defects
of the quadratic interpolant, and remain nonnegative. -/
theorem two_power_weights (hbase : 0 < W (15 / 4) - 403 / 200 * V (15 / 4))
    {p : ℝ} (hp : 15 / 4 ≤ p) :
    ∃ (k : ℕ) (D E : ℝ), 7 ≤ k ∧ 0 ≤ D ∧ 0 ≤ E ∧
      D * basisValue k + E * basisValue (k + 1) = V p ∧
      D * basisValue k * basisSlope k + E * basisValue (k + 1) * basisSlope (k + 1) = W p := by
  obtain ⟨k, hk, hs, ht⟩ := tail_bracketing hbase hp
  have hpos (j : ℕ) (hj : 7 ≤ j) : 0 < basisValue j :=
    lt_trans (by positivity) (basisValue_lower hj)
  obtain ⟨D, E, hD, hE, h₀, h₁⟩ := interpolation_weights (residual_value_pos hp)
    (hpos k hk) (hpos (k+1) (by omega)) hs ht
  exact ⟨k, D, E, hk, hD, hE, h₀, h₁⟩

end Riesz10S3.Tail
