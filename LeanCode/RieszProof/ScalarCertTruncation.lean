import RieszProof.ScalarCertMonomials
import RieszProof.ScalarCertSeriesFinite
import RieszProof.ScalarCertSeriesFull

namespace Riesz10S3.ScalarSeries
open ScalarBivar Finset MatchingCert
noncomputable section

theorem sum_prefix (n : ℕ) (hn : n ≤ 37) (y x : ℝ) :
    ∑ k ∈ range (n+4), (binom k y / 6^k) * physMono k x =
      Moments.L x * eval (prefixPoly n) y x := by
  have reduced {k : ℕ} (h : k ≤ 40) : physMono k x = quotient k y x := monomial_error h y x
  induction n with
  | zero =>
    simp only [zero_add, prefixPoly, eval_C, Rat.cast_zero, mul_zero, sum_range_succ, sum_range_zero,
      reduced (k := 0) (by decide), reduced (k := 1) (by decide), reduced (k := 2) (by decide),
      reduced (k := 3) (by decide)]
    simp [quotient]
  | succ n ih =>
    rw [show n+1+4 = (n+4)+1 by omega, sum_range_succ, ih (by omega), reduced (k := n+4) (by omega)]
    simp only [quotient, show ¬ n+4<4 by omega, if_false, Nat.add_sub_cancel, prefixPoly, eval_add,
      eval_mul, weight_eq]
    ring

private theorem four_nonneg (i : ℕ) : 0 ≤ fourCoeff i := by
  unfold fourCoeff
  exact sum_nonneg fun _ _ => by positivity

private theorem hnonneg (x : ℝ) (hx : 0 ≤ x) :
    ∀ cs : List ℚ, (∀ a ∈ cs, 0 ≤ a) → 0 ≤ horner x (fun q : ℚ => (q : ℝ)) cs
  | [],_ => le_rfl
  | a::cs,h => add_nonneg (by change 0 ≤ (a : ℝ); exact_mod_cast h a List.mem_cons_self)
      (mul_nonneg hx (hnonneg x hx cs (fun k hk => h k (List.mem_cons_of_mem _ hk))))

theorem hom_nonneg (i : ℕ) (y x : ℝ) (hx : 0 ≤ x) : 0 ≤ eval (hom i) y x := by
  simpa only [eval,hom,horner,mul_zero,add_zero] using hnonneg x hx ((List.range (i+1)).map
    (fun k => fourCoeff (i-k))) (by intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha; exact four_nonneg _)

theorem prefix_nonneg (n : ℕ) (y x : ℝ) (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ eval (prefixPoly n) y x := by
  induction n with
  | zero => simp [prefixPoly, eval_C]
  | succ n ih =>
    rw [prefixPoly,eval_add,eval_mul,weight_eq]
    exact add_nonneg ih (mul_nonneg (div_nonneg (binom_nonneg _ hy) (by positivity)) (hom_nonneg n y x hx))

/-- The positivity of the Taylor and Hermite remainders proves the actual fourth
divided-difference estimate for every certified truncation from degree 4 to 40. -/
theorem truncation_lower {N : ℕ} (h₄ : 4 ≤ N) (h₄₀ : N ≤ 40) {y x : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x < 6) (h₁ : x ≠ 1) (h₂ : x ≠ 7/2) :
    eval (Klo N) y x ≤ Moments.K (1+y) x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h₄
  have nl : n ≤ 36 := by omega
  have sh := shape_sum (n+3) y x
  rw [show n+3+2 = (n+1)+4 by omega, sum_prefix (n+1) (by omega)] at sh
  have hz := full_ge_shape n hy (by linarith : -7/5 ≤ (2*x-7)/5) (by linarith)
  rw [sh] at hz
  have H := mul_le_mul_of_nonneg_left hz (show 0 ≤ fac y by unfold fac; positivity)
  rw [full_scaled y x hx'] at H
  have hp := prefix_nonneg (n+1) y x hy hx
  have ha : eval expFive y x ≤ (5/6:ℝ)^y := by
    rw [expFive,eval_expPoly]
    convert (ScalarCert.five_sixths_lower hy hy').2 using 1 <;> norm_num
  have Lp : 0 < Moments.L x := by
    unfold Moments.L
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
  unfold Moments.K
  rw [le_div_iff₀ Lp, Klo, show n+4-3=n+1 by omega, eval_scale,eval_mul]
  have lower := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hp) Lp.le
  unfold fac at H
  norm_num
  linarith only [H,lower]

end
end Riesz10S3.ScalarSeries
