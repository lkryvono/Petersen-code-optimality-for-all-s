module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CAP.Interval.SeriesSound
public import CAP.Interval.Exp

/-!
# E6, interval arithmetic: the exponential function of a ball, soundness

* `horGo_inv`: Horner's rule with natural numbers for the denominators `k 0, k 1, …` yields the partial sum
  exactly (the invariant of `serGo_inv` for a general `k`).
* `horR_exp`: for `k i = i + 1` the partial sum is that of `∑ i, (-μ) ^ i / i!`.
* `exp_tail`: if `2 t ≤ n + 1` for `t ≥ 0`, the partial sum with `n` terms differs from `exp (-t)` by at most
  twice the term `n`.
* `abs_exp_neg_sub_le`: `t ↦ exp (-t)` has the Lipschitz constant `3` on `[-1, ∞)`.
* `expnB_sound`, `fexpn_sound`, `fexpnA_sound`: the ball of `expnB` contains `exp (-t)`.
-/

@[expose] public section

namespace CAP.Interval

open Finset

/-! ## Horner's rule for a general sequence of denominators -/

theorem horGo_zero (k : ℕ → ℕ) (s y off : ℕ) : horGo k s y 0 off = (1, 0, 1) := rfl

theorem horGo_succ (k : ℕ → ℕ) (s y c off : ℕ) : horGo k s y (c + 1) off =
    (s * k off * (horGo k s y c (off + 1)).2.2 + y * (horGo k s y c (off + 1)).2.1,
      y * (horGo k s y c (off + 1)).1, s * k off * (horGo k s y c (off + 1)).2.2) := rfl

/-- The triple of `horGo` stands for the partial sum, and its third entry is the product of the denominators. -/
theorem horGo_inv {k : ℕ → ℕ} {s y : ℕ} (hs : 0 < s) (hk : ∀ i, 0 < k i) : ∀ (c off : ℕ),
    0 < (horGo k s y c off).2.2 ∧
    (((horGo k s y c off).1 : ℝ) - (horGo k s y c off).2.1) / (horGo k s y c off).2.2
      = horR ((y : ℝ) / s) (fun j => (k (off + j) : ℝ)) c ∧
    ((horGo k s y c off).2.2 : ℝ) = (s : ℝ) ^ c * ∏ j ∈ range c, (k (off + j) : ℝ) := by
  intro c
  induction c with
  | zero => intro off; rw [horGo_zero]; simp [horR]
  | succ c ih =>
    intro off
    obtain ⟨hD, hv, hd⟩ := ih (off + 1)
    rw [horGo_succ]
    have hK : 0 < k off := hk off
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hKR : (0 : ℝ) < (k off : ℝ) := by exact_mod_cast hK
    have hDR : (0 : ℝ) < ((horGo k s y c (off + 1)).2.2 : ℝ) := by exact_mod_cast hD
    have e : (fun j => (k (off + (j + 1)) : ℝ)) = fun j => (k (off + 1 + j) : ℝ) := by
      funext j; rw [show off + (j + 1) = off + 1 + j by omega]
    refine ⟨Nat.mul_pos (Nat.mul_pos hs hK) hD, ?_, ?_⟩
    · show ((((s * k off * (horGo k s y c (off + 1)).2.2
            + y * (horGo k s y c (off + 1)).2.1 : ℕ) : ℝ))
          - ((y * (horGo k s y c (off + 1)).1 : ℕ) : ℝ))
            / ((s * k off * (horGo k s y c (off + 1)).2.2 : ℕ) : ℝ)
          = 1 - (y : ℝ) / s / (k (off + 0) : ℝ)
            * horR ((y : ℝ) / s) (fun j => (k (off + (j + 1)) : ℝ)) c
      rw [e, ← hv, Nat.add_zero]
      push_cast
      exact horner_step_real hsR.ne' hKR.ne' hDR.ne'
    · show (((s * k off * (horGo k s y c (off + 1)).2.2 : ℕ)) : ℝ) = _
      rw [prod_range_succ', pow_succ, e]
      push_cast
      rw [hd, Nat.add_zero]
      ring_nf

/-! ## The series of the exponential function -/

theorem prod_succ_cast (i : ℕ) : ∏ j ∈ range i, ((j + 1 : ℕ) : ℝ) = (i.factorial : ℝ) := by
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

/-- The partial sum of the series of `exp (-μ)` by Horner's rule. -/
theorem horR_exp (μ : ℝ) (N : ℕ) :
    horR μ (fun j => ((j + 1 : ℕ) : ℝ)) N = ∑ i ∈ range (N + 1), (-μ) ^ i / (i.factorial : ℝ) := by
  rw [horR_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_succ_cast, neg_pow μ i]

/-- **The tail of the series of `exp (-t)`.** -/
theorem exp_tail {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (h : 2 * t ≤ (n : ℝ) + 1) :
    |Real.exp (-t) - ∑ i ∈ range n, (-t) ^ i / (i.factorial : ℝ)| ≤ 2 * (t ^ n / (n.factorial : ℝ)) := by
  have hn : ‖((-t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
  have hx : ‖((-t : ℝ) : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [hn, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hc := Complex.exp_bound' hx
  have e : Complex.exp ((-t : ℝ) : ℂ) - ∑ m ∈ range n, ((-t : ℝ) : ℂ) ^ m / (m.factorial : ℂ)
      = ((Real.exp (-t) - ∑ i ∈ range n, (-t) ^ i / (i.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, hn] at hc
  linarith

/-- `t ↦ exp (-t)` has the Lipschitz constant `3` on `[-1, ∞)`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ 3 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rw [abs_sub_comm, abs_sub_comm b a] at h
    exact h
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-a) ≤ 3 := by
    have k1 : Real.exp (-a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have k2 := Real.exp_one_lt_d9
    linarith
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := Real.add_one_le_exp (-(b - a))
  have h5 : 0 < Real.exp (-a) := Real.exp_pos _
  have k1 := mul_le_mul_of_nonneg_left h4 h5.le
  have k2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ b - a)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith : a - b ≤ 0), h3]
  linarith

/-! ## The ball -/

/-- **Soundness of the ball of `exp (-t)`.** -/
theorem expnB_sound {p B N b r : ℕ} {t : ℝ} (hx : Enc p B b r t) (hok : (expnB p B N b r).2.2 = true) :
    Enc p B (expnB p B N b r).1 (expnB p B N b r).2.1 (Real.exp (-t)) := by
  have hS2 : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have hspos : 0 < 1 <<< p := by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _
  have hsR : ((1 <<< p : ℕ) : ℝ) = 2 ^ p := by rw [Nat.one_shiftLeft]; push_cast; rfl
  obtain ⟨hD, hv, hd⟩ := horGo_inv (k := Nat.succ) (s := 1 <<< p) (y := b - B) hspos (fun i => Nat.succ_pos i) N 0
  have hok' : (Nat.ble (((horGo Nat.succ (1 <<< p) (b - B) N 0).2.1 <<< p) / (horGo Nat.succ (1 <<< p) (b - B) N 0).2.2)
        (B + ((horGo Nat.succ (1 <<< p) (b - B) N 0).1 <<< p) / (horGo Nat.succ (1 <<< p) (b - B) N 0).2.2)
      && Nat.ble (2 * (b - B)) ((1 <<< p) * (N + 2)) && Nat.ble B b && Nat.ble r ((b - B) + (1 <<< p))) = true := hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok'
  obtain ⟨⟨⟨hle, htl⟩, hBb⟩, hr⟩ := hok'
  -- abbreviations
  generalize hg : horGo Nat.succ (1 <<< p) (b - B) N 0 = g at hD hv hd hle
  have hDR : (0 : ℝ) < (g.2.2 : ℝ) := by exact_mod_cast hD
  have hyR : ((b - B : ℕ) : ℝ) = (b : ℝ) - B := by rw [Nat.cast_sub hBb]
  have hμ0 : (0 : ℝ) ≤ ((b : ℝ) - B) / 2 ^ p := div_nonneg (by rw [← hyR]; exact Nat.cast_nonneg _) hS2.le
  have hyμ : ((b - B : ℕ) : ℝ) / ((1 <<< p : ℕ) : ℝ) = ((b : ℝ) - B) / 2 ^ p := by rw [hsR, hyR]
  -- the partial sum
  have hfun : (fun j => ((Nat.succ (0 + j) : ℕ) : ℝ)) = fun j => ((j + 1 : ℕ) : ℝ) := by
    funext j
    rw [Nat.zero_add]
  have hv' : ((g.1 : ℝ) - g.2.1) / g.2.2
      = ∑ i ∈ range (N + 1), (-(((b : ℝ) - B) / 2 ^ p)) ^ i / (i.factorial : ℝ) := by
    rw [hv, hyμ, hfun, horR_exp]
  have hd' : (g.2.2 : ℝ) = (2 ^ p) ^ N * (N.factorial : ℝ) := by
    rw [hd, hsR, hfun, prod_succ_cast]
  -- the tail at the midpoint
  have htl' : 2 * (((b : ℝ) - B) / 2 ^ p) ≤ ((N + 1 : ℕ) : ℝ) + 1 := by
    have h1 : (2 : ℝ) * ((b - B : ℕ) : ℝ) ≤ ((1 <<< p : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) := by exact_mod_cast htl
    rw [hsR, hyR] at h1
    rw [show 2 * (((b : ℝ) - B) / 2 ^ p) = (2 * ((b : ℝ) - B)) / 2 ^ p by ring, div_le_iff₀ hS2]
    push_cast at h1 ⊢
    linarith
  have htail := exp_tail hμ0 (n := N + 1) htl'
  have hT : 2 * ((((b : ℝ) - B) / 2 ^ p) ^ (N + 1) / ((N + 1).factorial : ℝ)) * 2 ^ p
      = (((2 * (b - B) ^ (N + 1)) <<< p : ℕ) : ℝ) / ((g.2.2 * (1 <<< p) * (N + 1) : ℕ) : ℝ) := by
    rw [Nat.shiftLeft_eq, Nat.factorial_succ]
    push_cast
    rw [hd', hsR, hyR, div_pow]
    have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    field_simp
    ring
  have hdenN : 0 < g.2.2 * (1 <<< p) * (N + 1) := Nat.mul_pos (Nat.mul_pos hD hspos) (Nat.succ_pos N)
  have hTlt := div_lt_floor_add_one ((2 * (b - B) ^ (N + 1)) <<< p) (g.2.2 * (1 <<< p) * (N + 1)) hdenN
  -- the two quotients of the midpoint
  have fP := floor_div_bounds (g.1 <<< p) g.2.2 hD
  have fQ := floor_div_bounds (g.2.1 <<< p) g.2.2 hD
  have hP1 : ((g.1 <<< p / g.2.2 : ℕ) : ℝ) ≤ ((g.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [le_div_iff₀ hDR]; exact fP.1
  have hP2 : ((g.1 <<< p : ℕ) : ℝ) / g.2.2 < ((g.1 <<< p / g.2.2 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDR]; exact fP.2
  have hQ1 : ((g.2.1 <<< p / g.2.2 : ℕ) : ℝ) ≤ ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [le_div_iff₀ hDR]; exact fQ.1
  have hQ2 : ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 < ((g.2.1 <<< p / g.2.2 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDR]; exact fQ.2
  have hSval : (∑ i ∈ range (N + 1), (-(((b : ℝ) - B) / 2 ^ p)) ^ i / (i.factorial : ℝ)) * 2 ^ p
      = ((g.1 <<< p : ℕ) : ℝ) / g.2.2 - ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [← hv', Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    field_simp
  -- the argument and the midpoint
  have hxt : |t * 2 ^ p - ((b : ℝ) - B)| ≤ r := hx
  have hxμ : |t - ((b : ℝ) - B) / 2 ^ p| * 2 ^ p ≤ r := by
    have e : |t - ((b : ℝ) - B) / 2 ^ p| * 2 ^ p = |t * 2 ^ p - ((b : ℝ) - B)| := by
      rw [← abs_of_pos hS2, ← abs_mul, abs_of_pos hS2]
      congr 1
      field_simp
    rw [e]
    exact hxt
  have hrR : (r : ℝ) ≤ ((b : ℝ) - B) + 2 ^ p := by
    have h1 : (r : ℝ) ≤ ((b - B : ℕ) : ℝ) + ((1 <<< p : ℕ) : ℝ) := by exact_mod_cast hr
    rwa [hsR, hyR] at h1
  have htm1 : -1 ≤ t := by
    have h1 := (abs_le.mp hxt).1
    have h2 : -(2 : ℝ) ^ p ≤ t * 2 ^ p := by linarith
    by_contra hcon
    rw [not_le] at hcon
    have h3 : t * 2 ^ p < -1 * 2 ^ p := mul_lt_mul_of_pos_right hcon hS2
    linarith
  have hlip := abs_exp_neg_sub_le htm1 (by linarith : (-1 : ℝ) ≤ ((b : ℝ) - B) / 2 ^ p)
  have a1 : |(Real.exp (-t) - Real.exp (-(((b : ℝ) - B) / 2 ^ p))) * 2 ^ p| ≤ 3 * (r : ℝ) := by
    rw [abs_mul, abs_of_pos hS2]
    calc |Real.exp (-t) - Real.exp (-(((b : ℝ) - B) / 2 ^ p))| * 2 ^ p
        ≤ (3 * |t - ((b : ℝ) - B) / 2 ^ p|) * 2 ^ p := mul_le_mul_of_nonneg_right hlip hS2.le
      _ = 3 * (|t - ((b : ℝ) - B) / 2 ^ p| * 2 ^ p) := by ring
      _ ≤ 3 * (r : ℝ) := mul_le_mul_of_nonneg_left hxμ (by norm_num)
  have a2 : |(Real.exp (-(((b : ℝ) - B) / 2 ^ p))
        - ∑ i ∈ range (N + 1), (-(((b : ℝ) - B) / 2 ^ p)) ^ i / (i.factorial : ℝ)) * 2 ^ p|
      ≤ (((2 * (b - B) ^ (N + 1)) <<< p / (g.2.2 * (1 <<< p) * (N + 1)) : ℕ) : ℝ) + 1 := by
    rw [abs_mul, abs_of_pos hS2]
    calc |Real.exp (-(((b : ℝ) - B) / 2 ^ p))
            - ∑ i ∈ range (N + 1), (-(((b : ℝ) - B) / 2 ^ p)) ^ i / (i.factorial : ℝ)| * 2 ^ p
        ≤ 2 * ((((b : ℝ) - B) / 2 ^ p) ^ (N + 1) / ((N + 1).factorial : ℝ)) * 2 ^ p :=
          mul_le_mul_of_nonneg_right htail hS2.le
      _ = (((2 * (b - B) ^ (N + 1)) <<< p : ℕ) : ℝ) / ((g.2.2 * (1 <<< p) * (N + 1) : ℕ) : ℝ) := hT
      _ ≤ (((2 * (b - B) ^ (N + 1)) <<< p / (g.2.2 * (1 <<< p) * (N + 1)) : ℕ) : ℝ) + 1 := hTlt.le
  show |Real.exp (-t) * 2 ^ p
        - (((B + ((horGo Nat.succ (1 <<< p) (b - B) N 0).1 <<< p) / (horGo Nat.succ (1 <<< p) (b - B) N 0).2.2
            - ((horGo Nat.succ (1 <<< p) (b - B) N 0).2.1 <<< p) / (horGo Nat.succ (1 <<< p) (b - B) N 0).2.2 : ℕ) : ℝ)
          - B)|
      ≤ ((3 * r + ((2 * (b - B) ^ (N + 1)) <<< p)
            / ((horGo Nat.succ (1 <<< p) (b - B) N 0).2.2 * (1 <<< p) * (N + 1)) + 3 : ℕ) : ℝ)
  rw [hg, Nat.cast_sub hle]
  push_cast
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hSval, hP1, hP2, hQ1, hQ2]

theorem fexpn_sound {p B N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fexpn p B N x) (Real.exp (-v)) := by
  intro h
  obtain ⟨h1, h2⟩ := withFlag_ok h
  exact expnB_sound (hx h2) h1

theorem fexpnA_sound {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fexpnA p B x) (Real.exp (-v)) := fexpn_sound hx

end CAP.Interval
