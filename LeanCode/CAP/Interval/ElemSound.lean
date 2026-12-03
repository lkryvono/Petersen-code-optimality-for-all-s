module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CAP.Interval.BoxesSound
public import CAP.Interval.Elem

/-!
# E6, interval arithmetic: the maximum, `e`, the logarithm and the inverse sine, soundness

`fmax_sound`, `eB_sound`, `flog_sound`, `fasin_sound`: each operation of `CAP/Interval/Elem.lean` returns a ball
that contains the value of its function.
-/

@[expose] public section

namespace CAP.Interval

open Finset

/-! ## The maximum and `e` -/

theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  rcases Nat.le_total a b with h | h
  · rw [Nat.ble_eq_true_of_le h, max_eq_right h]
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      rw [Nat.ble_eq_true_of_le (le_refl _), max_self]
    · have : Nat.ble a b = false := by
        rw [← Bool.not_eq_true]
        intro hc
        exact absurd (Nat.le_of_ble_eq_true hc) (Nat.not_le.mpr h')
      rw [this, max_eq_left h]

theorem fmax_sound {p B : ℕ} {x y : ℕ × ℕ × Bool} {u v : ℝ} (hx : FEnc p B x u) (hy : FEnc p B y v) :
    FEnc p B (fmax x y) (max u v) := by
  intro h
  have h' : (x.2.2 && y.2.2) = true := h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
  have ex := hx h1
  have ey := hy h2
  unfold Enc at ex ey
  show |max u v * 2 ^ p - (((natMax x.1 y.1 : ℕ) : ℝ) - B)| ≤ ((natMax x.2.1 y.2.1 : ℕ) : ℝ)
  have e : max (x.1 : ℝ) (y.1 : ℝ) - B = max ((x.1 : ℝ) - B) ((y.1 : ℝ) - B) := (max_sub_sub_right _ _ _).symm
  rw [natMax_eq, natMax_eq, Nat.cast_max, Nat.cast_max, max_mul_of_nonneg _ _ (two_pow_pos' p).le, e]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ex ey)

theorem eB_sound (p B : ℕ) : FEnc p B (eB p B) (Real.exp 1) := by
  intro _
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have f := floor_div_bounds (54365636569 <<< p) 20000000000 (by norm_num)
  have g := floor_div_bounds (3 <<< p) 20000000000 (by norm_num)
  show |Real.exp 1 * 2 ^ p - (((B + (54365636569 <<< p) / 20000000000 : ℕ) : ℝ) - B)|
      ≤ (((3 <<< p) / 20000000000 + 2 : ℕ) : ℝ)
  rw [Nat.shiftLeft_eq] at f g
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  push_cast at f g ⊢
  rw [abs_le]
  constructor <;> nlinarith [f.1, f.2, g.1, g.2, h1, h2, hS]

/-! ## The series of the logarithm -/

theorem log_series_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    2 * ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1) ≤ Real.log ((1 + t) / (1 - t)) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, ht1⟩)
  rw [Real.log_div (by linarith) (by linarith)]
  have h := sum_le_hasSum (range N) (fun k _ => mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    (pow_nonneg ht0 _)) hs
  have e : 2 * ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1)
      = ∑ k ∈ range N, 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  exact h

theorem log_series_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    Real.log ((1 + t) / (1 - t))
      ≤ 2 * ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1) + 2 * t ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2)) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, ht1⟩)
  rw [Real.log_div (by linarith) (by linarith)]
  have h1 := (hasSum_nat_add_iff' N).mpr hs
  have hy0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hy1 : t ^ 2 < 1 := by nlinarith
  have h2 : HasSum (fun j : ℕ => 2 * t ^ (2 * N + 1) / (2 * N + 1) * (t ^ 2) ^ j)
      (2 * t ^ (2 * N + 1) / (2 * N + 1) * (1 - t ^ 2)⁻¹) := (hasSum_geometric_of_lt_one hy0 hy1).mul_left _
  have h3 := hasSum_le (fun j => by
    show 2 * (1 / (2 * ((j + N : ℕ) : ℝ) + 1)) * t ^ (2 * (j + N) + 1)
      ≤ 2 * t ^ (2 * N + 1) / (2 * N + 1) * (t ^ 2) ^ j
    have e : t ^ (2 * (j + N) + 1) = t ^ (2 * N + 1) * (t ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e]
    have hpos : 0 ≤ t ^ (2 * N + 1) * (t ^ 2) ^ j := mul_nonneg (pow_nonneg ht0 _) (pow_nonneg hy0 _)
    have hfrac : 1 / (2 * ((j + N : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc 2 * (1 / (2 * ((j + N : ℕ) : ℝ) + 1)) * (t ^ (2 * N + 1) * (t ^ 2) ^ j)
        ≤ 2 * (1 / (2 * (N : ℝ) + 1)) * (t ^ (2 * N + 1) * (t ^ 2) ^ j) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          linarith
      _ = 2 * t ^ (2 * N + 1) / (2 * N + 1) * (t ^ 2) ^ j := by ring) h1 h2
  have e : ∑ k ∈ range N, 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)
      = 2 * ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : 2 * t ^ (2 * N + 1) / (2 * N + 1) * (1 - t ^ 2)⁻¹
      = 2 * t ^ (2 * N + 1) / ((2 * N + 1) * (1 - t ^ 2)) := by
    rw [← div_eq_mul_inv, div_div]
  rw [e, e2] at h3
  linarith

/-! ## The logarithm of a ball -/

theorem logGo_succ (n2 d2 c off : ℕ) : logGo n2 d2 (c + 1) off
    = (d2 * (logGo n2 d2 c (off + 1)).2 + (2 * off + 1) * (n2 * (logGo n2 d2 c (off + 1)).1),
       (2 * off + 1) * (d2 * (logGo n2 d2 c (off + 1)).2)) := rfl

theorem logGo_eq (n2 d2 : ℕ) (hd : 0 < d2) : ∀ c off : ℕ,
    0 < (logGo n2 d2 c off).2 ∧
    ((logGo n2 d2 c off).1 : ℝ) / (logGo n2 d2 c off).2
      = ∑ k ∈ range c, ((n2 : ℝ) / d2) ^ k / (2 * ((off + k : ℕ) : ℝ) + 1) := by
  intro c
  induction c with
  | zero =>
    intro off
    refine ⟨Nat.one_pos, ?_⟩
    show ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = _
    simp
  | succ c ih =>
    intro off
    obtain ⟨hq, he⟩ := ih (off + 1)
    rw [logGo_succ]
    refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos hd hq), ?_⟩
    have hqR : (0 : ℝ) < (logGo n2 d2 c (off + 1)).2 := by exact_mod_cast hq
    have hdR : (0 : ℝ) < d2 := by exact_mod_cast hd
    have e1 : ∑ k ∈ range c, ((n2 : ℝ) / d2) ^ (k + 1) / (2 * ((off + (k + 1) : ℕ) : ℝ) + 1)
        = (n2 : ℝ) / d2 * ∑ k ∈ range c, ((n2 : ℝ) / d2) ^ k / (2 * ((off + 1 + k : ℕ) : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      push_cast
      ring
    rw [sum_range_succ', e1, ← he]
    push_cast
    field_simp
    ring

theorem logLo_def (p N u : ℕ) : logLo p N u
    = (2 * (u - 2 ^ p) * (logGo ((u - 2 ^ p) * (u - 2 ^ p)) ((u + 2 ^ p) * (u + 2 ^ p)) N 0).1 * 2 ^ p)
      / ((u + 2 ^ p) * (logGo ((u - 2 ^ p) * (u - 2 ^ p)) ((u + 2 ^ p) * (u + 2 ^ p)) N 0).2) := by
  show ((2 * (u - 1 <<< p) * (logGo ((u - 1 <<< p) * (u - 1 <<< p)) ((u + 1 <<< p) * (u + 1 <<< p)) N 0).1) <<< p)
      / ((u + 1 <<< p) * (logGo ((u - 1 <<< p) * (u - 1 <<< p)) ((u + 1 <<< p) * (u + 1 <<< p)) N 0).2) = _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]

theorem logTail_def (p N u : ℕ) : logTail p N u
    = (2 * (u - 2 ^ p) ^ (2 * N + 1) * 2 ^ p)
      / ((2 * N + 1) * (u + 2 ^ p) ^ (2 * N - 1) * ((u + 2 ^ p) * (u + 2 ^ p) - (u - 2 ^ p) * (u - 2 ^ p))) := by
  show ((2 * (u - 1 <<< p) ^ (2 * N + 1)) <<< p)
      / ((2 * N + 1) * (u + 1 <<< p) ^ (2 * N - 1) * ((u + 1 <<< p) * (u + 1 <<< p) - (u - 1 <<< p) * (u - 1 <<< p))) = _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]

/-- The two bounds for the logarithm at a point `u / 2 ^ p ≥ 1`. -/
theorem logLo_bounds (p N u : ℕ) (hu : 2 ^ p ≤ u) :
    (logLo p N u : ℝ) ≤ Real.log ((u : ℝ) / 2 ^ p) * 2 ^ p ∧
    (1 ≤ N → Real.log ((u : ℝ) / 2 ^ p) * 2 ^ p ≤ (logLo p N u : ℝ) + logTail p N u + 2) := by
  rw [logLo_def, logTail_def]
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have huR : (2 : ℝ) ^ p ≤ u := by exact_mod_cast hu
  set n : ℕ := u - 2 ^ p with hn
  set d : ℕ := u + 2 ^ p with hd
  have hnR : (n : ℝ) = u - 2 ^ p := by rw [hn, Nat.cast_sub hu]; push_cast; ring
  have hdR : (d : ℝ) = u + 2 ^ p := by rw [hd]; push_cast; ring
  have hd0 : (0 : ℝ) < d := by rw [hdR]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnd : (n : ℝ) < d := by rw [hnR, hdR]; linarith
  have hdN : 0 < d := by exact_mod_cast hd0
  set t : ℝ := (n : ℝ) / d with ht
  have ht0 : 0 ≤ t := div_nonneg hn0 hd0.le
  have ht1 : t < 1 := by rw [ht, div_lt_one hd0]; exact hnd
  have hquot : (1 + t) / (1 - t) = (u : ℝ) / 2 ^ p := by
    rw [ht, hnR, hdR]
    have h1 : (u : ℝ) + 2 ^ p ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨hq, he⟩ := logGo_eq (n * n) (d * d) (Nat.mul_pos hdN hdN) N 0
  set P : ℕ := (logGo (n * n) (d * d) N 0).1 with hP
  set Q : ℕ := (logGo (n * n) (d * d) N 0).2 with hQ
  have hqR : (0 : ℝ) < Q := by exact_mod_cast hq
  -- the partial sum
  have hsum : 2 * ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1) = 2 * t * ((P : ℝ) / Q) := by
    rw [he, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e : ((n * n : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) = t ^ 2 := by
      rw [ht]
      push_cast
      rw [div_pow]
      ring
    rw [e, ← pow_mul, pow_succ]
    push_cast
    ring
  have f := floor_div_bounds (2 * n * P * 2 ^ p) (d * Q) (Nat.mul_pos hdN hq)
  have hval : 2 * t * ((P : ℝ) / Q) * 2 ^ p = ((2 * n * P * 2 ^ p : ℕ) : ℝ) / ((d * Q : ℕ) : ℝ) := by
    rw [ht]
    push_cast
    field_simp
  have hdQ : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdN hq
  have hfl : (((2 * n * P * 2 ^ p) / (d * Q) : ℕ) : ℝ) ≤ 2 * t * ((P : ℝ) / Q) * 2 ^ p := by
    rw [hval, le_div_iff₀ hdQ]
    exact f.1
  have hfu : 2 * t * ((P : ℝ) / Q) * 2 ^ p < (((2 * n * P * 2 ^ p) / (d * Q) : ℕ) : ℝ) + 1 := by
    rw [hval, div_lt_iff₀ hdQ]
    exact f.2
  have hlow := log_series_lower ht0 ht1 N
  rw [hquot, hsum] at hlow
  refine ⟨by nlinarith [hlow, hfl], fun hN => ?_⟩
  have hup := log_series_upper ht0 ht1 N
  rw [hquot, hsum] at hup
  -- the tail
  have hnn : n * n ≤ d * d := Nat.mul_le_mul (by exact_mod_cast hnd.le) (by exact_mod_cast hnd.le)
  have hdd : (0 : ℝ) < (d : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
  set den : ℕ := (2 * N + 1) * d ^ (2 * N - 1) * (d * d - n * n) with hden
  have hdenR : (den : ℝ) = (2 * (N : ℝ) + 1) * (d : ℝ) ^ (2 * N - 1) * ((d : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
    rw [hden, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnn]
    push_cast
    ring
  have hden0 : (0 : ℝ) < den := by
    rw [hdenR]
    positivity
  have hdenN : 0 < den := by exact_mod_cast hden0
  have g := floor_div_bounds (2 * n ^ (2 * N + 1) * 2 ^ p) den hdenN
  have hpow : (d : ℝ) ^ (2 * N + 1) = (d : ℝ) ^ (2 * N - 1) * (d : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have htail : 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) * 2 ^ p
      = ((2 * n ^ (2 * N + 1) * 2 ^ p : ℕ) : ℝ) / den := by
    rw [hdenR, ht, div_pow, div_pow, hpow]
    push_cast
    have h1 : (d : ℝ) ^ (2 * N - 1) ≠ 0 := by positivity
    have h2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    have h3 : (d : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := hdd.ne'
    have h4 : (1 : ℝ) - (n : ℝ) ^ 2 / (d : ℝ) ^ 2 ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have := (eq_div_iff h2).mp h
      linarith
    field_simp
  have hgu : 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) * 2 ^ p
      < (((2 * n ^ (2 * N + 1) * 2 ^ p) / den : ℕ) : ℝ) + 1 := by
    rw [htail, div_lt_iff₀ hden0]
    exact g.2
  nlinarith [hup, hfu, hgu]

/-- **The logarithm of a ball.** -/
theorem flog_sound {p B N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (flog p B N x) (Real.log v) := by
  intro h
  have h' : (x.2.2 && Nat.ble (B + 2 ^ p + x.2.1) x.1 && Nat.ble 1 N) = true := by
    have h0 : (x.2.2 && Nat.ble (Nat.add (Nat.add B (Nat.shiftLeft 1 p)) x.2.1) x.1 && Nat.ble 1 N) = true := h
    rwa [show Nat.shiftLeft 1 p = 2 ^ p from Nat.one_shiftLeft p] at h0
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  have hb : B + 2 ^ p + x.2.1 ≤ x.1 := Nat.le_of_ble_eq_true h2
  have hN : 1 ≤ N := Nat.le_of_ble_eq_true h3
  have ex := hx h1
  unfold Enc at ex
  rw [abs_le] at ex
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have k1 : x.2.1 ≤ x.1 := by omega
  have k2 : B ≤ x.1 - x.2.1 := by omega
  have k3 : B ≤ x.1 + x.2.1 := by omega
  have hloN : 2 ^ p ≤ x.1 - x.2.1 - B := by omega
  have hhiN : 2 ^ p ≤ x.1 + x.2.1 - B := by omega
  have hbR : (B : ℝ) + 2 ^ p + x.2.1 ≤ x.1 := by exact_mod_cast hb
  have hloR : ((x.1 - x.2.1 - B : ℕ) : ℝ) = (x.1 : ℝ) - x.2.1 - B := by
    rw [Nat.cast_sub k2, Nat.cast_sub k1]
  have hhiR : ((x.1 + x.2.1 - B : ℕ) : ℝ) = (x.1 : ℝ) + x.2.1 - B := by
    rw [Nat.cast_sub k3]
    push_cast
    ring
  have hlo0 : (0 : ℝ) < ((x.1 - x.2.1 - B : ℕ) : ℝ) / 2 ^ p := by
    apply div_pos _ hS
    rw [hloR]
    linarith
  have hv1 : ((x.1 - x.2.1 - B : ℕ) : ℝ) / 2 ^ p ≤ v := by
    rw [div_le_iff₀ hS, hloR]
    linarith [ex.1]
  have hv2 : v ≤ ((x.1 + x.2.1 - B : ℕ) : ℝ) / 2 ^ p := by
    rw [le_div_iff₀ hS, hhiR]
    linarith [ex.2]
  have hv0 : 0 < v := lt_of_lt_of_le hlo0 hv1
  have hl1 := Real.log_le_log hlo0 hv1
  have hl2 := Real.log_le_log hv0 hv2
  have b1 := (logLo_bounds p N (x.1 - x.2.1 - B) hloN).1
  have b2 := (logLo_bounds p N (x.1 + x.2.1 - B) hhiN).2 hN
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = logLo p N (x.1 - x.2.1 - B) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = logLo p N (x.1 + x.2.1 - B) + logTail p N (x.1 + x.2.1 - B) + 2 := ⟨_, rfl⟩
  have hX1 : (lo : ℝ) ≤ Real.log v * 2 ^ p := by
    rw [hlo]
    nlinarith
  have hX2 : Real.log v * 2 ^ p ≤ (hi : ℝ) := by
    rw [hhi]
    push_cast
    nlinarith
  have hle : lo ≤ hi := by exact_mod_cast hX1.trans hX2
  have hm := Nat.div_mul_le_self (lo + hi) 2
  have hmle : (lo + hi) / 2 ≤ hi := by omega
  have hgoal : |Real.log v * 2 ^ p - (((B + (lo + hi) / 2 : ℕ) : ℝ) - B)| ≤ ((hi - (lo + hi) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmle, abs_le]
    have hmR : (((lo + hi) / 2 : ℕ) : ℝ) * 2 ≤ (lo : ℝ) + hi := by exact_mod_cast hm
    push_cast
    constructor <;> linarith
  rw [hlo, hhi] at hgoal
  exact hgoal

/-! ## The inverse sine -/

theorem point_enc (p B c : ℕ) (hc : B ≤ c) : FEnc p B (c, 0, true) (((c - B : ℕ) : ℝ) / 2 ^ p) := by
  intro _
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  show |((c - B : ℕ) : ℝ) / 2 ^ p * 2 ^ p - ((c : ℝ) - B)| ≤ ((0 : ℕ) : ℝ)
  rw [div_mul_cancel₀ _ hS.ne', Nat.cast_sub hc]
  simp

/-- **The inverse sine of a ball.** -/
theorem fasin_sound {p B T w ρ : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fasin p B T x w ρ) (Real.arcsin v) := by
  intro h
  set s1 := fsinA p B T (w - ρ, 0, true) with hs1
  set s2 := fsinA p B T (w + ρ, 0, true) with hs2
  have h' : (x.2.2 && s1.2.2 && s2.2.2 && Nat.ble B (w - ρ) && Nat.ble ρ w &&
      Nat.ble (2 * (w + ρ - B)) (3 * 2 ^ p) && Nat.ble (s1.1 + s1.2.1) (x.1 - x.2.1) && Nat.ble x.2.1 x.1 &&
      Nat.ble (x.1 + x.2.1) (s2.1 - s2.2.1) && Nat.ble s2.2.1 s2.1) = true := by
    have h0 : (x.2.2 && s1.2.2 && s2.2.2 && Nat.ble B (Nat.sub w ρ) && Nat.ble ρ w &&
        Nat.ble (Nat.mul 2 (Nat.sub (Nat.add w ρ) B)) (Nat.mul 3 (Nat.shiftLeft 1 p)) &&
        Nat.ble (Nat.add s1.1 s1.2.1) (Nat.sub x.1 x.2.1) && Nat.ble x.2.1 x.1 &&
        Nat.ble (Nat.add x.1 x.2.1) (Nat.sub s2.1 s2.2.1) && Nat.ble s2.2.1 s2.1) = true := h
    rwa [show Nat.shiftLeft 1 p = 2 ^ p from Nat.one_shiftLeft p] at h0
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hxf, hs1f⟩, hs2f⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := h'
  have c1' : B ≤ w - ρ := Nat.le_of_ble_eq_true c1
  have c2' : ρ ≤ w := Nat.le_of_ble_eq_true c2
  have c3' : 2 * (w + ρ - B) ≤ 3 * 2 ^ p := Nat.le_of_ble_eq_true c3
  have c4' : s1.1 + s1.2.1 ≤ x.1 - x.2.1 := Nat.le_of_ble_eq_true c4
  have c5' : x.2.1 ≤ x.1 := Nat.le_of_ble_eq_true c5
  have c6' : x.1 + x.2.1 ≤ s2.1 - s2.2.1 := Nat.le_of_ble_eq_true c6
  have c7' : s2.2.1 ≤ s2.1 := Nat.le_of_ble_eq_true c7
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  set lo : ℝ := ((w - ρ - B : ℕ) : ℝ) / 2 ^ p with hlo
  set hi : ℝ := ((w + ρ - B : ℕ) : ℝ) / 2 ^ p with hhi
  have e1 := (fsinA_sound (T := T) (point_enc p B (w - ρ) c1')) hs1f
  have e2 := (fsinA_sound (T := T) (point_enc p B (w + ρ) (by omega))) hs2f
  have ex := hx hxf
  unfold Enc at e1 e2 ex
  rw [abs_le] at e1 e2 ex
  have c4R : (s1.1 : ℝ) + s1.2.1 ≤ (x.1 : ℝ) - x.2.1 := by
    have : ((s1.1 + s1.2.1 : ℕ) : ℝ) ≤ ((x.1 - x.2.1 : ℕ) : ℝ) := by exact_mod_cast c4'
    rwa [Nat.cast_sub c5', Nat.cast_add] at this
  have c6R : (x.1 : ℝ) + x.2.1 ≤ (s2.1 : ℝ) - s2.2.1 := by
    have : ((x.1 + x.2.1 : ℕ) : ℝ) ≤ ((s2.1 - s2.2.1 : ℕ) : ℝ) := by exact_mod_cast c6'
    rwa [Nat.cast_sub c7', Nat.cast_add] at this
  have hsl : Real.sin lo ≤ v := by
    have : Real.sin lo * 2 ^ p ≤ v * 2 ^ p := by linarith [e1.2, ex.1]
    exact le_of_mul_le_mul_right this hS
  have hsu : v ≤ Real.sin hi := by
    have : v * 2 ^ p ≤ Real.sin hi * 2 ^ p := by linarith [e2.1, ex.2]
    exact le_of_mul_le_mul_right this hS
  have hlo0 : 0 ≤ lo := div_nonneg (Nat.cast_nonneg _) hS.le
  have hhi32 : hi ≤ 3 / 2 := by
    rw [hhi, div_le_iff₀ hS]
    have : ((2 * (w + ρ - B) : ℕ) : ℝ) ≤ ((3 * 2 ^ p : ℕ) : ℝ) := by exact_mod_cast c3'
    push_cast at this
    linarith
  have hlohi : lo ≤ hi := by
    rw [hlo, hhi]
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast (by omega : w - ρ - B ≤ w + ρ - B)
  have hpi := Real.pi_gt_three
  have hv : v ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(Real.neg_one_le_sin lo).trans hsl, hsu.trans (Real.sin_le_one hi)⟩
  have hloI : lo ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hhiI : hi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have a1 : lo ≤ Real.arcsin v := (Real.le_arcsin_iff_sin_le hloI hv).mpr hsl
  have a2 : Real.arcsin v ≤ hi := (Real.arcsin_le_iff_le_sin hv hhiI).mpr hsu
  show |Real.arcsin v * 2 ^ p - ((w : ℝ) - B)| ≤ (ρ : ℝ)
  have hloR : lo * 2 ^ p = (w : ℝ) - ρ - B := by
    rw [hlo, div_mul_cancel₀ _ hS.ne', Nat.cast_sub c1', Nat.cast_sub c2']
  have hhiR : hi * 2 ^ p = (w : ℝ) + ρ - B := by
    rw [hhi, div_mul_cancel₀ _ hS.ne', Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [abs_le]
  constructor <;> nlinarith [a1, a2, hloR, hhiR, hS]

end CAP.Interval
