import RieszProof.ScalarCertCover
import RieszProof.ScalarCertBridgeData

/-! Uniform real bounds on the entire interval (61/20 ≤ p ≤ 15/4). -/

namespace Riesz10S3.ScalarCover.Bridge

/-- Every bridge row bounds the same genuine exponential functions throughout its interval. -/
theorem form_positive (s : Form) (hs : s ∈ forms) (z : ℝ)
    (hl : 1 / 20 ≤ z) (hu : z ≤ 3 / 4) :
    0 < s.val z ((2 : ℝ) ^ z) ((5 / 6 : ℝ) ^ z) := by
  obtain ⟨r, hr, hrl, hru⟩ := chain_sound 25 385 rows (z * 512)
    coverage (by norm_num; linarith) (by norm_num; linarith)
  have hpowers := r.power_bounds 512 5 6 (by decide) (by decide) (by decide) z
    (by simpa using hrl) (by simpa using hru) (List.all_eq_true.mp root_checks r hr)
  have hsign := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp sign_checks r hr : r.signs 512 forms = true) s hs)
  exact (by exact_mod_cast hsign : (0 : ℝ) < (s.lower r.box (r.lo / 512) (r.hi / 512) : ℚ)).trans_le
    (s.lower_sound r.box (r.lo / 512) (r.hi / 512) z _ _ (by positivity)
      (by unfold Row.box; positivity) (by unfold Row.box; positivity)
      (by push_cast; linarith) (by push_cast; linarith)
      hpowers.1 hpowers.2.1 hpowers.2.2.1 hpowers.2.2.2)

private theorem split_three {b : ℝ} (hb : 0 < b) (p : ℝ) :
    b ^ p = b ^ (3 : ℕ) * b ^ (p - 3) := by
  convert (Real.rpow_add hb 3 (p - 3)) using 1 <;> norm_num

/-- C14 with the analytic coefficients written exactly as in Appendix C.1.
The two K quantities are the explicit value and derivative formulas at zero. -/
theorem coefficient_bounds {p : ℝ} (hp : 61 / 20 ≤ p) (hp' : p ≤ 15 / 4) :
    let D := p + 4 + (2 * p - 4) * (2 : ℝ) ^ p
    let U := p + 3 + (p - 3) * (2 : ℝ) ^ p
    let numB := (26 * p - 68) * (2 : ℝ) ^ p + 16 * p + 68
    let a := (5 / 6 : ℝ) ^ p
    let lam := U / 12905.859375
    let K := 24 / 49 * (a - 1 + p / 5 - D / 30 + 4 * U / 25)
    let Kd := 24 / 49 * (p * a / 6 - p / 5 + 11 * D / 180 - 8 * U / 25) + 101 / 42 * K
    let h := 10 / 3 * (D - 38642.578125 * lam)
    let d := 0.3 * (D - p) - 0.6 * 19303.7890625 * lam
    27 * U / (125 * D) < 0.07 ∧ 9 * numB / (500 * D) < 0.18 ∧
    0.45 < 102.5 * (K - 383.4375 * lam) ∧ 0.01 < Kd - 53 * lam ∧
    9 < h ∧ 0 < d ∧ d < 0.65 := by
  let z := p - 3
  have reserve (s : Form) (hs : s ∈ forms) :=
    form_positive s hs z (by dsimp [z]; linarith) (by dsimp [z]; linarith)
  have hA := reserve aPrice (by simp [forms])
  have hB := reserve bPrice (by simp [forms])
  have hK := reserve contact (by simp [forms])
  have hKd := reserve slope (by simp [forms])
  have hh := reserve harmonic (by simp [forms])
  have hd := reserve costLower (by simp [forms])
  have hdu := reserve costUpper (by simp [forms])
  have hD : 0 < p + 4 + (2 * p - 4) * (2 : ℝ) ^ p := by
    linarith only [hp, mul_nonneg (show 0 ≤ 2 * p - 4 by linarith)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)]
  dsimp only
  rw [div_lt_iff₀ (mul_pos (by norm_num) hD), div_lt_iff₀ (mul_pos (by norm_num) hD)]
  rw [split_three (by norm_num : (0 : ℝ) < 2) p, split_three (by norm_num : (0 : ℝ) < 5/6) p]
  norm_num [aPrice, bPrice, contact, slope, harmonic, costLower, costUpper, Form.val, z]
    at hA hB hK hKd hh hd hdu ⊢
  exact ⟨by linarith only [hA], by linarith only [hB], by linarith only [hK],
    by linarith only [hKd], by linarith only [hh], by linarith only [hd], by linarith only [hdu]⟩

end Riesz10S3.ScalarCover.Bridge
