import RieszProof.ScalarCertKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Soundness of rational boxes for the two exponentials in the bridge. -/

namespace Riesz10S3.ScalarCover

private theorem term_sound (c lo hi : ℚ) {x : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) :
    (term c lo hi : ℝ) ≤ c * x := by
  unfold term
  split_ifs with h <;> push_cast <;>
    first | exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
          | exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast le_of_not_ge h)

noncomputable def Form.val (s : Form) (z t v : ℝ) : ℝ :=
  s.a + s.b * z + s.c * t + s.d * (z * t) + s.e * v + s.f * (z * v)

private theorem product_mem {l u a b : ℚ} {x y : ℝ} (hx : l ≤ x) (hx' : x ≤ u)
    (hy : a ≤ y) (hy' : y ≤ b) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    ((l * a : ℚ) : ℝ) ≤ x * y ∧ x * y ≤ ((u * b : ℚ) : ℝ) := by
  simpa only [Rat.cast_mul] using And.intro
    (mul_le_mul hx hy (by exact_mod_cast ha) ((by exact_mod_cast hl : 0 ≤ (l : ℝ)).trans hx))
    (mul_le_mul hx' hy' ((by exact_mod_cast ha : 0 ≤ (a : ℝ)).trans hy)
      (((by exact_mod_cast hl : 0 ≤ (l : ℝ)).trans hx).trans hx'))

theorem Form.lower_sound (s : Form) (box : Box) (l u : ℚ) (z t v : ℝ)
    (hl : 0 ≤ l) (ht : 0 ≤ box.lowerTwo) (hv : 0 ≤ box.lowerOther)
    (hzl : l ≤ z) (hzu : z ≤ u) (htl : box.lowerTwo ≤ t) (htu : t ≤ box.upperTwo)
    (hvl : box.lowerOther ≤ v) (hvu : v ≤ box.upperOther) :
    (s.lower box l u : ℝ) ≤ s.val z t v := by
  simpa only [Form.lower, Form.val, Rat.cast_add] using
    add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (le_refl (s.a : ℝ)) (term_sound s.b l u hzl hzu))
      (term_sound s.c _ _ htl htu))
      (term_sound s.d _ _ (product_mem hzl hzu htl htu hl ht).1
        (product_mem hzl hzu htl htu hl ht).2))
      (term_sound s.e _ _ hvl hvu))
      (term_sound s.f _ _ (product_mem hzl hzu hvl hvu hl hv).1
        (product_mem hzl hzu hvl hvu hl hv).2)

theorem chain_sound (start finish : Nat) (rows : List Row) (u : ℝ)
    (hc : chain start finish rows = true) (hl : start ≤ u) (hu : u < finish) :
    ∃ r ∈ rows, (r.lo : ℝ) ≤ u ∧ u ≤ r.hi := by
  induction rows generalizing start with
  | nil => exact False.elim (hu.not_ge (by simpa [of_decide_eq_true hc] using hl))
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp hc
    by_cases inside : u ≤ r.hi
    · exact ⟨r, List.mem_cons_self, (of_decide_eq_true hr).symm ▸ hl, inside⟩
    · obtain ⟨s, hs, hsu⟩ := ih _ ht (le_of_not_ge inside)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsu⟩

private theorem nat_ratio_pow_le {a b c d n m : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a ^ n * d ^ m ≤ c ^ m * b ^ n) :
    ((a : ℝ) / b) ^ n ≤ ((c : ℝ) / d) ^ m := by
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem scale_pos : 0 < scale := by decide

theorem Row.power_bounds (r : Row) (N a b : ℕ) (hN : N ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) (hz : ℝ) (hl : r.lo ≤ hz * N) (hu : hz * N ≤ r.hi)
    (checks : r.roots N a b = true) :
    (r.box.lowerTwo : ℝ) ≤ (2 : ℝ) ^ hz ∧ (2 : ℝ) ^ hz ≤ r.box.upperTwo ∧
    (r.box.lowerOther : ℝ) ≤ ((a : ℝ) / b) ^ hz ∧
      ((a : ℝ) / b) ^ hz ≤ r.box.upperOther := by
  simp only [Row.roots, Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := checks
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbase : 0 < (a : ℝ) / b := by positivity
  have hbase' : (a : ℝ) / b ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hab)
  have h₁' : ((r.twoLo : ℝ) / scale) ^ N ≤ (2 : ℝ) ^ r.lo := by
    simpa using nat_ratio_pow_le (a := r.twoLo) (c := 2) (d := 1)
      scale_pos Nat.zero_lt_one (by simpa using h₁)
  have h₂' : (2 : ℝ) ^ r.hi ≤ ((r.twoHi : ℝ) / scale) ^ N := by
    simpa using nat_ratio_pow_le (a := 2) (b := 1) (c := r.twoHi)
      Nat.zero_lt_one scale_pos (by simpa using h₂)
  have l₂ : (2 : ℝ) ^ r.lo ≤ ((2 : ℝ) ^ hz) ^ N := by
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl
  have u₂ : ((2 : ℝ) ^ hz) ^ N ≤ (2 : ℝ) ^ r.hi := by
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu
  have lo : ((a : ℝ) / b) ^ r.hi ≤ (((a : ℝ) / b) ^ hz) ^ N := by
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul hbase.le] using
      Real.rpow_le_rpow_of_exponent_ge hbase hbase' hu
  have hi : (((a : ℝ) / b) ^ hz) ^ N ≤ ((a : ℝ) / b) ^ r.lo := by
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul hbase.le] using
      Real.rpow_le_rpow_of_exponent_ge hbase hbase' hl
  simpa only [Row.box, Rat.cast_div, Rat.cast_natCast] using And.intro
    (le_of_pow_le_pow_left₀ hN (by positivity) (h₁'.trans l₂)) ⟨
    le_of_pow_le_pow_left₀ hN (by positivity) (u₂.trans h₂'),
    le_of_pow_le_pow_left₀ hN (by positivity) ((nat_ratio_pow_le scale_pos hb h₃).trans lo),
    le_of_pow_le_pow_left₀ hN (by positivity) (hi.trans (nat_ratio_pow_le hb scale_pos h₄))⟩

end Riesz10S3.ScalarCover
