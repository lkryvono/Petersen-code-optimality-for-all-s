import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The normalized signed Riesz potential and its degree-47 truncation
from section 4 of `pentagons.tex`. The exponent is `p=s/2`. -/

noncomputable section
namespace Subharmonic.Series
open Finset Real

def coeff (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => coeff b n * ((n:ℝ)+1+2*b) / ((n:ℝ)+3)

def f (p z : ℝ) : ℝ :=
  if p = 0 then -Real.log (1-z) else ((1-z)^(-p)-1)/p

def partialSum (b z : ℝ) : ℝ := ∑ n ∈ range 46, coeff b n * z^(n+2)

theorem coeff_range {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (n : ℕ) :
    0 ≤ coeff b n ∧ coeff b n ≤ 1 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [coeff]
    exact ⟨div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity),
      (div_le_one (by positivity)).2
        ((mul_le_mul_of_nonneg_right ih.2 (by positivity)).trans (by linarith))⟩

private def binom (p : ℝ) (n : ℕ) := Ring.choose (p+n-1) n

private theorem binom_recur (p : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * binom p (n+1) = (p+n) * binom p n := by
  simpa [binom, add_sub_cancel_right, Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
    show p + ((n:ℝ)+1) - 1 = p+n by ring] using
    Ring.choose_smul_choose (p+(n:ℝ)) (k := 1) (n := n+1) (by omega)

private theorem binom_coeff (p : ℝ) (n : ℕ) :
    binom p (n+2) = p * ((1+p)/2) * coeff ((1+p)/2) n := by
  induction n with
  | zero =>
    have h := binom_recur p 1
    norm_num [binom, Ring.choose_one_right] at h
    change Ring.choose (p+2-1) 2 = p*((1+p)/2)*1
    nlinarith only [h]
  | succ n ih =>
    have h := binom_recur p (n+2)
    rw [ih] at h
    simp only [Nat.cast_add, Nat.cast_ofNat] at h
    rw [coeff]
    field_simp
    nlinarith only [h]

private theorem binom_hasSum (p z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => binom p n * z^n) (1/(1-z)^p) := by
  have hball : z ∈ Metric.eball (0:ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_one] using hz
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, binom] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero p).hasSum hball

private theorem log_coeff (n : ℕ) : (1/2) * coeff (1/2) n = 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [coeff, Nat.cast_succ]
    field_simp at ih ⊢
    nlinarith only [ih]

theorem normalized_hasSum {p z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => ((1+p)/2) * coeff ((1+p)/2) n * z^(n+2)) (f p z - z) := by
  by_cases hp : p = 0
  · subst p
    have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_pow_div_log_of_abs_lt_one hz)
    convert h using 1 <;> try rfl
    · ext n
      simp only [add_zero, log_coeff, Nat.cast_add, Nat.cast_one]
      ring
    · simp [f]
  · have h := ((hasSum_nat_add_iff' 2).2 (binom_hasSum p z hz)).mul_left (1/p)
    convert h using 1 <;> try rfl
    · ext n
      rw [binom_coeff]
      field_simp
    · have hpos : 0 ≤ 1-z := by linarith [(abs_lt.mp hz).2]
      simp only [sum_range_succ, sum_range_zero, binom, Nat.cast_zero, Ring.choose_zero_right,
        Nat.cast_one, Ring.choose_one_right, add_sub_cancel_right, pow_zero, pow_one, one_mul,
        zero_add, f, if_neg hp, Real.rpow_neg hpos]
      field_simp
      ring

/-- Every omitted term of the ordinary competing cloud is nonnegative. -/
theorem lower {p z : ℝ} (hp : -1 ≤ p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hz' : z < 1) :
    z + ((1+p)/2) * partialSum ((1+p)/2) z ≤ f p z := by
  let b := (1+p)/2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hu : b ≤ 1 := by dsimp [b]; linarith
  have he := normalized_hasSum (p := p) (z := z) (by rwa [abs_of_nonneg hz])
  have h := sum_le_hasSum (range 46) (fun n _ =>
    mul_nonneg (mul_nonneg hb (coeff_range hb hu n).1) (pow_nonneg hz _)) he
  change z + b * partialSum b z ≤ f p z
  simpa only [partialSum, mul_assoc, ← mul_sum, le_sub_iff_add_le', add_comm] using h

/-- After degree 47 the tail on a reference edge is bounded by the indicated
geometric series. -/
theorem upper {p z : ℝ} (hp : -1 ≤ p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 2/3) :
    f p z ≤ z + ((1+p)/2) * partialSum ((1+p)/2) z + ((1+p)/2) * (3*(2/3)^48) := by
  let b := (1+p)/2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hu : b ≤ 1 := by dsimp [b]; linarith
  have he := normalized_hasSum (p := p) (z := z) (by rw [abs_of_nonneg hz]; linarith)
  have ht := (hasSum_nat_add_iff' 46).2 he
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2/3:ℝ)) (by norm_num)).mul_left
    (b * (2/3)^48)
  have hle (n : ℕ) : b * coeff b (n+46) * z^(n+46+2) ≤ b*(2/3)^48*(2/3)^n := by
    calc
      _ ≤ b * (2/3)^(n+46+2) :=
        mul_le_mul ((mul_le_mul_of_nonneg_left (coeff_range hb hu _).2 hb).trans_eq (mul_one b))
          (pow_le_pow_left₀ hz hz' _) (pow_nonneg hz _) hb
      _ = _ := by rw [show n+46+2 = 48+n by omega, pow_add]; ring
  have h := hasSum_le hle ht hgeom
  change f p z - z - (∑ n ∈ range 46, b * coeff b n * z^(n+2)) ≤ _ at h
  simp only [mul_assoc, ← mul_sum] at h
  change f p z ≤ z + b * partialSum b z + b*(3*(2/3)^48)
  unfold partialSum
  linarith only [h]

end Subharmonic.Series
