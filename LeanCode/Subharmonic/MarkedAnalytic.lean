import Subharmonic.MarkedCertificate



/-! A marked edge gives a strict resolvent gap on the seven large-parameter
intervals. The reference shell sums and the positivity of the scalar remainder
are used separately. -/
namespace Subharmonic.Marked
noncomputable section
open Finset

theorem remainder_nonneg {a : ℝ} (r : Row a) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ remainder r.u r.w x :=
  div_nonneg (mul_nonneg (by linarith [r.offset]) (sq_nonneg _)) (by linarith)

theorem remainder_mono {a : ℝ} (r : Row a) {x y : ℝ}
    (hx : r.lo * (3/4) ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    remainder r.u r.w x ≤ remainder r.u r.w y := by
  let k := r.lo * (3/4)
  have hk : 0 < k := mul_pos r.lo_pos (by norm_num)
  have ht (d : ℝ) : g r.u r.w (k+d) = g r.u r.w k +
      (3*k^2-2*r.u*k+v r.u)*d + (3*k-r.u)*d^2 + d^3 := by unfold g; ring
  have hkx : 0 ≤ x-k := sub_nonneg.mpr hx
  have hky : 0 ≤ y-k := sub_nonneg.mpr (hx.trans hxy)
  have hd : x-k ≤ y-k := sub_le_sub_right hxy _
  have h₂ : 0 ≤ 3*k-r.u := sub_nonneg.mpr r.bend.le
  have h₁ : 0 ≤ 3*k^2-2*r.u*k+v r.u := r.slope.le
  have ex := ht (x-k)
  have ey := ht (y-k)
  rw [add_sub_cancel] at ex ey
  have gx : 0 ≤ g r.u r.w x := by rw [ex]; positivity [r.cubic.le]
  have gg : g r.u r.w x ≤ g r.u r.w y := by
    rw [ex, ey]
    gcongr
  have sx : 0 ≤ x+2*r.u-1 := by linarith [r.offset]
  have ss : S r.u r.w x ≤ S r.u r.w y := by
    unfold S
    gcongr
    linarith
  exact div_le_div₀ (by unfold S; exact mul_nonneg (by linarith [r.offset]) (sq_nonneg _))
    ss (by linarith) (by linarith)

theorem shell_surplus {a : ℝ} (r : Row a) (ha : 0 < a) (ha' : a < 1) :
    reference (fun z => remainder r.u r.w (a*z)) < remainder r.u r.w (a*(3/4)) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hsn := Real.sqrt_nonneg (5:ℝ)
  have hq : qPlus < 1 := by unfold qPlus; nlinarith
  have hm : qMinus < 1 := by unfold qMinus; linarith
  have den (t : ℝ) (ht : t ≤ 1) : 0 < 1-a*t := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht)]
  have hc := den (3/4) (by norm_num)
  have hmid := den (1/2) (by norm_num)
  have hminus := den qMinus hm.le
  have hplus := den qPlus hq.le
  have iden : numerator r.u r.w a =
      (remainder r.u r.w (a*(3/4)) - reference (fun z => remainder r.u r.w (a*z))) *
      ((1-a*(3/4))*(1-a*qMinus)*(1-a*(1/2))*(1-a*qPlus)) := by
    have clear (A B C D p q s t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
        (ht : t ≠ 0) : A*q*s*t - 10*B*p*s*t - 25*C*p*q*t - 10*D*p*q*s =
          (A/p - (10*(B/q) + 25*(C/s) + 10*(D/t))) * (p*q*s*t) := by
      field_simp
      ring
    exact clear _ _ _ _ _ _ _ _ hc.ne' hminus.ne' hmid.ne' hplus.ne'
  exact sub_pos.mp (pos_of_mul_pos_left (iden ▸ r.marked) (by positivity))

end
end Subharmonic.Marked
