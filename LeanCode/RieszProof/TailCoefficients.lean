import RieszProof.Tail
import RieszProof.ScalarCert

/-! Bounds on the coefficients of the tail minorant in Appendix C.2. -/

noncomputable section
namespace Riesz10S3.Tail
open Real

theorem residual_bound {p : ℝ} (hp : 15 / 4 ≤ p) : 0 < W p - 403 / 200 * V p :=
  residual_bound_on_tail (lt_trans (by norm_num : (0 : ℝ) < 17 / 4000)
    ScalarCert.tail_residual_base) hp

private theorem input_base : 0 < W (15 / 4) - 403 / 200 * V (15 / 4) :=
  lt_trans (by norm_num : (0 : ℝ) < 17 / 4000) ScalarCert.tail_residual_base

private theorem slope_above_linear {p : ℝ} (hp : 15 / 4 ≤ p) : 2 * p / 5 < W p / V p := by
  apply (lt_div_iff₀ (residual_value_pos hp)).mpr
  unfold W V
  nlinarith only [sq_nonneg (p - 33 / 14), mul_nonneg (show 0 ≤ p - 2 by linarith)
    (rpow_nonneg (show 0 ≤ (5 / 6 : ℝ) by norm_num) p)]

private theorem two_pow_fraction : (2 : ℝ) ^ (5 / 7 : ℝ) < 5 / 3 := by
  apply lt_of_pow_lt_pow_left₀ 7 (by norm_num)
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]
  norm_num

private theorem pow_envelope {p : ℝ} {k : ℕ} (hp : p < 5 * ((k : ℝ) + 2) / 7) :
    (2 : ℝ) ^ p < (5 / 3 : ℝ) ^ (k + 2) := calc
  _ < (2 : ℝ) ^ ((5 / 7 : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  _ = ((2 : ℝ) ^ (5 / 7 : ℝ)) ^ (k + 2) := by rw [rpow_mul (by norm_num), rpow_natCast]
  _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg (by norm_num) _) two_pow_fraction.le _

private theorem geometric_identity (j : ℕ) :
    50 / 9 * (10 / 21 : ℝ) ^ j * ((7 / 2 : ℝ) ^ j / 2) = (5 / 3 : ℝ) ^ (j + 2) := by
  rw [pow_add, show (5 / 3 : ℝ) = 10 / 21 * (7 / 2) by norm_num, mul_pow]
  ring

private theorem residual_price {p : ℝ} {j : ℕ} (hp : 15 / 4 ≤ p) (hj : 7 ≤ j)
    (hexp : p < 5 * ((j : ℝ) + 2) / 7) :
    V p < 50 / 9 * (10 / 21 : ℝ) ^ j * basisValue j := by
  have hV : V p < (2 : ℝ) ^ p := by
    unfold V
    linarith only [hp, rpow_pos_of_pos (show 0 < (5 / 6 : ℝ) by norm_num) p]
  exact hV.trans ((pow_envelope hexp).trans_le ((geometric_identity j) ▸
    (mul_le_mul_of_nonneg_left (basisValue_lower hj).le (by positivity))))

private theorem decaying_prices {j : ℕ} (hj : 7 ≤ j) :
    (j - 1 : ℝ) * (10 / 21 : ℝ) ^ j ≤ 6 / 180 ∧
      (5 * j - 4 : ℝ) * (10 / 21 : ℝ) ^ j ≤ 31 / 180 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ (10 / 21 : ℝ) j, Nat.cast_succ]
    have hpow : 0 ≤ (10 / 21 : ℝ) ^ j := by positivity
    have hprod := mul_nonneg (show 0 ≤ (j : ℝ) - 7 by exact sub_nonneg.mpr (by exact_mod_cast hj)) hpow
    constructor <;> nlinarith only [hpow, hprod, ih.1, ih.2]

private theorem paid_coefficients {p : ℝ} {j : ℕ} (hp : 15 / 4 ≤ p) (hj : 7 ≤ j)
    (hexp : p < 5 * ((j : ℝ) + 2) / 7) :
    (j - 1 : ℝ) * V p ≤ 5 / 27 * basisValue j ∧
      (5 * j - 4 : ℝ) * V p ≤ 155 / 162 * basisValue j := by
  have price := residual_price hp hj hexp
  have d := decaying_prices hj
  have hV : 0 ≤ basisValue j := le_trans (by positivity) (basisValue_lower hj).le
  have hj' : (7 : ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left price.le (show 0 ≤ (j - 1 : ℝ) by linarith),
      mul_le_mul_of_nonneg_right d.1 hV]
  · nlinarith only [mul_le_mul_of_nonneg_left price.le (show 0 ≤ (5 * j - 4 : ℝ) by linarith),
      mul_le_mul_of_nonneg_right d.2 hV]

private theorem starting_quadratic : 21 / 40 < (5 / 6 : ℝ) ^ (7 / 2 : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 2 (rpow_nonneg (by norm_num) _)
  rw [← rpow_natCast ((5 / 6 : ℝ) ^ (7 / 2 : ℝ)), ← rpow_mul (by norm_num)]
  norm_num

private theorem low_coefficients {p : ℝ} (hp : 15 / 4 ≤ p) :
    9 / 40 < p / 5 - 1 + (5 / 6 : ℝ) ^ p ∧ 1 < p - 4 + 4 * (5 / 6 : ℝ) ^ p := by
  have hlog : -(1 / 5 : ℝ) ≤ log (5 / 6) := by
    convert one_sub_inv_le_log_of_pos (show 0 < (5 / 6 : ℝ) by norm_num) using 1
    norm_num
  have hproduct := mul_nonneg (show 0 ≤ p - 7 / 2 by linarith) (sub_nonneg.mpr hlog)
  have he := add_one_le_exp (log (5 / 6) * (p - 7 / 2))
  have hp' : (5 / 6 : ℝ) ^ p =
      (5 / 6 : ℝ) ^ (7 / 2 : ℝ) * exp (log (5 / 6) * (p - 7 / 2)) := calc
    _ = (5 / 6 : ℝ) ^ ((7 / 2 : ℝ) + (p - 7 / 2)) := by rw [show (7 / 2 : ℝ) + (p - 7 / 2) = p by ring]
    _ = _ := by rw [rpow_add (by norm_num), rpow_def_of_pos (by norm_num) (p - 7 / 2)]
  constructor
  · nlinarith only [hp', starting_quadratic,
      mul_le_mul_of_nonneg_left (show 1 - (p - 7 / 2) / 5 ≤ exp (log (5 / 6) * (p - 7 / 2))
        by nlinarith only [hproduct, he]) (rpow_nonneg (show 0 ≤ (5 / 6 : ℝ) by norm_num) (7 / 2)),
      mul_nonneg (show 0 ≤ p - 7 / 2 by linarith)
        (sub_nonneg.mpr (rpow_le_one (show 0 ≤ (5 / 6 : ℝ) by norm_num) (by norm_num)
          (show 0 ≤ (7 / 2 : ℝ) by norm_num)))]
  · by_cases hp5 : p ≤ 5
    · have h := rpow_le_rpow_of_exponent_ge (show 0 < (5 / 6 : ℝ) by norm_num) (by norm_num) hp5
      norm_num at h
      linarith
    · linarith only [hp5, rpow_pos_of_pos (show 0 < (5 / 6 : ℝ) by norm_num) p]

private theorem weighted_payment {D E A B u v c z : ℝ} (hz : 0 < z)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hmass : D * A + E * B = z)
    (ha : u * z ≤ c * A) (hb : v * z ≤ c * B) : u * D + v * E ≤ c :=
  (mul_le_mul_iff_left₀ hz).mp (calc
    (u * D + v * E) * z = D * (u * z) + E * (v * z) := by ring
    _ ≤ D * (c * A) + E * (c * B) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hD) (mul_le_mul_of_nonneg_left hb hE)
    _ = c * z := by rw [← hmass]; ring)

/-- Construction of the sparse polynomial at every exponent in the tail.
The last two inequalities are the quadratic and the linear coefficient
conditions after the substitution x = 3(1+t). -/
theorem tail_coefficients {p : ℝ} (hp : 15 / 4 ≤ p) :
    ∃ (k : ℕ) (D E : ℝ), 7 ≤ k ∧ 0 ≤ D ∧ 0 ≤ E ∧
      D * basisValue k + E * basisValue (k + 1) = V p ∧
      D * basisValue k * basisSlope k + E * basisValue (k + 1) * basisSlope (k + 1) = W p ∧
      0 < p / 5 - 1 + (5 / 6 : ℝ) ^ p - (k - 1 : ℝ) * D - k * E ∧
      0 < p - 4 + 4 * (5 / 6 : ℝ) ^ p - (5 * k - 4 : ℝ) * D - (5 * k + 1 : ℝ) * E := by
  obtain ⟨k, D, E, hk, hD, hE, hmass, hslope⟩ := two_power_weights input_base hp
  have hnext : 7 ≤ k + 1 := by omega
  have hV := residual_value_pos hp
  have hpos (j : ℕ) (hj : 7 ≤ j) : 0 ≤ basisValue j :=
    le_trans (by positivity) (basisValue_lower hj).le
  have hmax (j : ℕ) (hj : 7 ≤ j) (hjk : j ≤ k+1) :
      basisSlope j ≤ (k + 2 : ℝ) / (7 / 2) :=
    (basisSlope_bounds hj).2.le.trans ((div_le_div_iff_of_pos_right (by norm_num)).2
      (by have h : (j : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast hjk
          push_cast at h; linarith))
  have hbound : W p / V p ≤ (k + 2 : ℝ) / (7 / 2) := (div_le_iff₀ hV).2 (calc
    W p = _ := hslope.symm
    _ ≤ D * basisValue k * ((k + 2 : ℝ) / (7 / 2)) +
        E * basisValue (k+1) * ((k + 2 : ℝ) / (7 / 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hmax k hk (by omega)) (mul_nonneg hD (hpos k hk)))
        (mul_le_mul_of_nonneg_left (hmax (k+1) hnext le_rfl) (mul_nonneg hE (hpos _ hnext)))
    _ = _ := by rw [← hmass]; ring)
  have hexp : p < 5 * (k + 2 : ℝ) / 7 := by linarith only [(slope_above_linear hp).trans_le hbound]
  have ck := paid_coefficients hp hk hexp
  have ck' := paid_coefficients hp hnext (by push_cast; linarith)
  have paid1 := weighted_payment hV hD hE hmass ck.1 ck'.1
  have paid2 := weighted_payment hV hD hE hmass ck.2 ck'.2
  push_cast at paid1 paid2
  exact ⟨k, D, E, hk, hD, hE, hmass, hslope, by linarith only [paid1, (low_coefficients hp).1],
    by linarith only [paid2, (low_coefficients hp).2]⟩

end Riesz10S3.Tail
