import Subharmonic.ControlRows
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Degree elevation of the 46 parameter controls of the ordinary-cell proof. -/
namespace Subharmonic.Control
open Finset

noncomputable def weight (i : ℕ) (b : ℝ) : ℝ :=
  (Nat.choose 45 i : ℝ) * b^i * (1-b)^(45-i)

theorem weight_nonneg (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ weight i b := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _))
      (pow_nonneg (sub_nonneg.mpr hb') _)

theorem weight_sum (b : ℝ) : ∑ i ∈ range 46, weight i b = 1 := by
  simpa [weight, add_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using
    (add_pow b (1-b) 45).symm

private noncomputable def form (d : ℕ) (f : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), (f i : ℝ) * x^i * (1-x)^(d-i)

private theorem elevate (d : ℕ) (f : ℕ → ℚ) (hlast : f (d+1) = 0) (x : ℝ) (a b : ℚ) :
    form (d+1) (lift a b f) x = ((a:ℝ)*(1-x)+(b:ℝ)*x) * form d f x := by
  unfold form lift
  simp only [Rat.cast_add, Rat.cast_mul, add_mul, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_range_succ, hlast]
    simp only [Rat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [show d+1-i = d-i+1 by have := mem_range.mp hi; omega, pow_succ]
      ring
  · rw [sum_range_succ']
    simp [prev, pow_succ, mul_sum, mul_assoc, mul_comm, mul_left_comm]

private theorem entry_last (n : ℕ) : entry n 46 = 0 := by
  simp [entry, ← Nat.choose_eq_fast_choose]

private theorem form_weights (n : ℕ) (b : ℝ) : form 45 (entry n) b =
    ∑ i ∈ range 46, weight i b * (Ordinary.control i (n+2) : ℝ) := by
  simp [form, entry, weight, ← Nat.choose_eq_fast_choose, mul_comm, mul_left_comm, mul_assoc]

private theorem form_step (n : ℕ) (hn : n < 45) (x : ℝ) :
    ((n : ℝ)+3)*form 45 (entry (n+1)) x =
      ((n : ℝ)+1+2*x)*form 45 (entry n) x := by
  have h : form 46 (lift (n+3) (n+3) (entry (n+1))) x =
      form 46 (lift (n+1) (n+3) (entry n)) x := by
    exact sum_congr rfl fun i hi => by rw [rows_checked ⟨n, hn⟩ ⟨i, mem_range.mp hi⟩]
  rw [elevate 45 _ (entry_last (n+1)), elevate 45 _ (entry_last n)] at h
  push_cast at h
  linarith only [h]

theorem interpolate (b : ℝ) (c : ℕ → ℝ) (h0 : c 0 = 1)
    (hstep : ∀ n : ℕ, c (n+1) = c n * ((n:ℝ)+1+2*b)/((n:ℝ)+3)) (n : ℕ) (hn : n ≤ 45) :
    ∑ i ∈ range 46, weight i b * (Ordinary.control i (n+2) : ℝ) = c n := by
  induction n with
  | zero => simpa [Ordinary.control, h0] using weight_sum b
  | succ n ih =>
    rw [← form_weights, hstep]
    apply (eq_div_iff (by positivity)).2
    simpa only [mul_comm (form ..), mul_comm (c n), form_weights n b, ih (by omega)]
      using form_step n (by omega) b

end Subharmonic.Control
