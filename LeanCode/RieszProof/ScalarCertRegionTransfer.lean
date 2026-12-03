import RieszProof.ScalarCertTruncation
import RieszProof.ScalarCertRegions

namespace Riesz10S3.ScalarBivar
noncomputable section

def normalized (y x : ℝ) := Moments.phi (1+y) x / Moments.h' (1+y)
def denominator (x : ℝ) := (6-x)*(41-6*x)
def innerDot (x : ℝ) := x/3-1
def ell (x : ℝ) := x^6/62500-0.0106

private theorem bridges (y : ℝ) :
    Moments.lam (1+y) = ScalarMiddle.lam y ((2:ℝ)^(1+y)) ∧
    Moments.d (1+y) = ScalarMiddle.d y ((2:ℝ)^(1+y)) ∧
    Moments.h' (1+y) = ScalarMiddle.hp y ((2:ℝ)^(1+y)) := by
  norm_num [Moments.D,Moments.U,Moments.lam,Moments.h,Moments.h',Moments.d,
    ScalarMiddle.D,ScalarMiddle.U,ScalarMiddle.lam,ScalarMiddle.hp,ScalarMiddle.d]
  exact ⟨by ring, by ring, by ring⟩

theorem weighted_normalized (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 40) {y x : ℝ}
    (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    Moments.L x * eval (Rlo n) y x ≤ denominator x * Moments.h' (1+y) * normalized y x := by
  obtain ⟨la, db, hb⟩ := bridges y
  have w := weighted_transfer n (by linarith : 0 ≤ y) hy' hx hx'
    (fun h₁ h₂ => ScalarSeries.truncation_lower hlo hhi (by linarith) hy' hx (by linarith) h₁ h₂)
  have dep : 0 < denominator x := mul_pos (by linarith) (by linarith)
  have Hpos : 0 < Moments.h' (1+y) := hb ▸ (ScalarMiddle.coefficient_bounds hy hy').2.2.1
  have b : Moments.B x = ScalarMiddle.Bpoly x := by norm_num [Moments.B,ScalarMiddle.Bpoly]; ring
  unfold normalized Moments.phi
  rw [la,db,b]
  change Moments.L x * eval (Rlo n) y x ≤ denominator x * Moments.h' (1+y) *
      ( _ / denominator x / Moments.h' (1+y))
  field_simp [dep.ne',Hpos.ne']
  unfold Moments.L
  dsimp only at w
  linarith only [w]

structure RegionFacts (y x : ℝ) : Prop where
  denom_pos : 0 < denominator x
  hp_pos : 0 < Moments.h' (1+y)
  min_pos : 0 < eval hminus y x
  min_le : eval hminus y x ≤ Moments.h' (1+y)
  le_max : Moments.h' (1+y) ≤ eval hminus y x + 126 * ScalarMiddle.eps
  weighted : Moments.L x * eval (Rlo 36) y x ≤ denominator x * Moments.h' (1+y) * normalized y x

theorem regionFacts {y x : ℝ} (hy : 0.005 ≤ y) (hy' : y ≤ 1.7) (hx : 0 ≤ x) (hx' : x ≤ 4.71) :
    RegionFacts y x := by
  obtain ⟨la,db,hb⟩ := bridges y
  have H := ScalarMiddle.coefficient_bounds hy hy'
  have w := weighted_transfer 36 (by linarith : 0 ≤ y) hy' hx hx'
    (fun h₁ h₂ => ScalarSeries.truncation_lower (by decide) (by decide) (by linarith) hy' hx (by linarith) h₁ h₂)
  have e := ScalarMiddle.enclosure_transfer (Klo := (0:ℝ)) (K := 0) (by linarith : 0 ≤ y) hy' hx hx'
    (le_refl (0:ℝ))
  have dep : 0 < denominator x := mul_pos (by linarith) (by linarith)
  have Hpos : 0 < Moments.h' (1+y) := hb ▸ H.2.2.1
  refine ⟨dep,Hpos,?_,?_,?_,?_⟩
  · simpa only [eval_hminus] using H.1
  · simpa only [eval_hminus,hb] using e.2.1
  · rw [eval_hminus,hb]
    linarith only [e.2.2]
  · have b : Moments.B x = ScalarMiddle.Bpoly x := by norm_num [Moments.B,ScalarMiddle.Bpoly]; ring
    unfold normalized Moments.phi
    rw [la,db,b]
    change Moments.L x * eval (Rlo 36) y x ≤ denominator x * Moments.h' (1+y) *
      ( _ / denominator x / Moments.h' (1+y))
    field_simp [dep.ne',Hpos.ne']
    unfold Moments.L
    dsimp only at w
    linarith only [w]

theorem eval_denom (y x : ℝ) : eval denom y x = denominator x := by
  norm_num [denom,eval_mul,eval_sub,eval_C,eval_X,eval_scale,denominator]
theorem eval_contact (y x : ℝ) : eval contact y x = Moments.L x := by
  norm_num [contact,eval_mul,eval_sub,eval_C,eval_X,eval_pow,Moments.L]
theorem eval_dotSq (y x : ℝ) : eval dotSq y x = (innerDot x)^2 := by
  norm_num [dotSq,dot,eval_scale,eval_pow,eval_sub,eval_X,eval_C,innerDot]; ring
theorem eval_ell (y x : ℝ) : eval elliptic y x = ell x := by
  norm_num [elliptic,eval_scale,eval_pow,eval_sub,eval_X,eval_C,ell]; ring

private theorem L_nonneg (x : ℝ) : 0 ≤ Moments.L x := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem p_core_transfer {y x : ℝ} (facts : RegionFacts y x) (htest : 0 < eval pCore y x) :
    -0.0096*(Moments.L x/81) ≤ normalized y x := by
  norm_num [pCore,eval_add,eval_mul,eval_scale,eval_denom] at htest
  apply (mul_le_mul_iff_right₀ (mul_pos facts.denom_pos facts.hp_pos)).mp
  have lift := mul_nonneg (L_nonneg x) (mul_nonneg facts.denom_pos.le (sub_nonneg.mpr facts.min_le))
  nlinarith only [mul_nonneg (L_nonneg x) htest.le, facts.weighted, lift]

theorem lower_moment {y x : ℝ} (facts : RegionFacts y x) (hy : 0 ≤ y) (hx : x ≤ 4.71)
    (htest : 0 < eval lowerMoment y x) :
    -(0.0213*y)*(Moments.L x/81)/(1-innerDot x) ≤ normalized y x := by
  norm_num [lowerMoment,eval_add,eval_mul,eval_sub,eval_scale,eval_C,eval_X,eval_Y] at htest
  have xpos : 0 < 6-x := by linarith
  have e : 1 - innerDot x = (6-x)/3 := by unfold innerDot; ring
  rw [e,div_le_iff₀ (div_pos xpos (by norm_num))]
  apply (mul_le_mul_iff_right₀ (mul_pos (show 0<41-6*x by linarith) facts.hp_pos)).mp
  have lift := mul_nonneg (mul_nonneg (L_nonneg x) hy)
    (mul_nonneg (show 0 ≤ 41-6*x by linarith) (sub_nonneg.mpr facts.min_le))
  have w := facts.weighted
  unfold denominator at w
  nlinarith only [mul_nonneg (L_nonneg x) htest.le,w,lift]

theorem band_transfer {y x : ℝ} (a : Bi) (facts : RegionFacts y x) (hx : 0 ≤ x) (hx' : x ≤ 4.71)
    (ha : 0 ≤ eval a y x) (htest : 0 < eval (band a) y x) :
    eval a y x * ell x * (Moments.L x/81) ≤ normalized y x := by
  have ex : ell x ≤ 0.19 := by
    unfold ell
    have hx6 := pow_le_pow_left₀ hx hx' 6
    norm_num at hx6 ⊢
    linarith
  have adjust : Moments.h' (1+y)*ell x ≤ eval hminus y x * ell x + 0.19*(126*ScalarMiddle.eps) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr facts.min_le) (sub_nonneg.mpr ex),facts.le_max]
  norm_num [band,eval_sub,eval_mul,eval_denom,eval_C,eval_add,eval_scale,eval_ell] at htest
  apply (mul_le_mul_iff_right₀ (mul_pos facts.denom_pos facts.hp_pos)).mp
  have lift := mul_le_mul_of_nonneg_left adjust (mul_nonneg (mul_nonneg facts.denom_pos.le ha) (L_nonneg x))
  unfold ScalarMiddle.eps at lift
  nlinarith only [mul_le_mul_of_nonneg_left htest.le (L_nonneg x),lift,facts.weighted]

theorem q_core_transfer {y x : ℝ} (a : ℚ) (q : Bi) (facts : RegionFacts y x) (hy : 0 ≤ y)
    (hq : 0 ≤ eval q y x) (htest : 0 < eval (qCore a q) y x) :
    (a : ℝ)*y < eval q y x + normalized y x := by
  have adjust :
      eval hminus y x * (eval q y x - a*y) - (max (a:ℝ) 0)*126*ScalarMiddle.eps*y ≤
        Moments.h' (1+y) * (eval q y x - a*y) := by
    have dq := mul_nonneg (sub_nonneg.mpr facts.min_le) hq
    rcases le_total (a:ℝ) 0 with ha | ha
    · rw [max_eq_right ha]
      nlinarith only [dq,mul_nonneg (sub_nonneg.mpr facts.min_le) (neg_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hy))]
    · rw [max_eq_left ha]
      nlinarith only [dq,mul_nonneg (sub_nonneg.mpr facts.le_max) (mul_nonneg ha hy)]
  simp only [qCore,eval_add,eval_mul,eval_sub,eval_C,eval_scale,eval_contact,eval_denom,eval_Y] at htest
  norm_cast at htest
  push_cast at htest
  unfold ScalarMiddle.eps at adjust
  apply (mul_lt_mul_iff_right₀ (mul_pos facts.denom_pos facts.hp_pos)).mp
  nlinarith only [htest, facts.weighted, mul_le_mul_of_nonneg_left adjust facts.denom_pos.le]

private theorem multiply_price {b : ℝ} (hb : 0 < b) (v n t : ℝ) :
    b*(v+(n/b)*t)=b*v+n*t := by
  rw [mul_add, ← mul_assoc, mul_comm b (n/b), div_mul_cancel₀ _ hb.ne']

theorem ordinary_transfer {y x : ℝ} (n b : Bi) (facts : RegionFacts y x)
    (hn : 0 ≤ eval n y x) (hb : 0 < eval b y x) (htest : 0 < eval (ordinary n b) y x) :
    0 < normalized y x + (eval n y x / eval b y x)*(innerDot x)^2 := by
  simp only [ordinary,eval_add,eval_mul,eval_contact,eval_denom,eval_dotSq] at htest
  have lift := mul_nonneg (sub_nonneg.mpr facts.min_le) (mul_nonneg hn (mul_nonneg facts.denom_pos.le (sq_nonneg (innerDot x))))
  have tmp : 0 < eval b y x * normalized y x + eval n y x * (innerDot x)^2 := by
    apply (mul_pos_iff_of_pos_left (mul_pos facts.denom_pos facts.hp_pos)).mp
    nlinarith only [htest,lift,mul_le_mul_of_nonneg_left facts.weighted hb.le]
  apply (mul_pos_iff_of_pos_left hb).mp
  rwa [multiply_price hb]

theorem marked_transfer {y x : ℝ} (n b : Bi) (facts : RegionFacts y x)
    (hx : 0 ≤ x) (hx' : x ≤ 4.71) (hn : 0 ≤ eval n y x) (hb : 0 < eval b y x)
    (htest : 0 < eval (ordinaryHigh n b) y x) :
    7.964*(eval n y x/eval b y x) - 0.00045 <
      normalized y x + (eval n y x/eval b y x)*(innerDot x)^2 := by
  have hsq : (innerDot x)^2 ≤ 7.964 := by
    unfold innerDot
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx'),hx]
  simp only [ordinaryHigh,hplus,eval_add,eval_mul,eval_scale,eval_contact,eval_denom,eval_dotSq,eval_sub,eval_C] at htest
  norm_num at htest
  have c := mul_nonneg (sub_nonneg.mpr facts.min_le) (mul_nonneg hb.le facts.denom_pos.le)
  have m := mul_nonneg (sub_nonneg.mpr facts.le_max) (mul_nonneg hn (mul_nonneg facts.denom_pos.le (sub_nonneg.mpr hsq)))
  unfold ScalarMiddle.eps at m
  have tmp : 7.964*eval n y x - 0.00045*eval b y x <
      eval b y x*normalized y x + eval n y x*(innerDot x)^2 := by
    apply (mul_lt_mul_iff_right₀ (mul_pos facts.denom_pos facts.hp_pos)).mp
    nlinarith only [htest,c,m,mul_le_mul_of_nonneg_left facts.weighted hb.le]
  apply (mul_lt_mul_iff_right₀ hb).mp
  rw [multiply_price hb]
  have left : eval b y x*(7.964*(eval n y x/eval b y x)-0.00045) =
      7.964*eval n y x-0.00045*eval b y x := by
    calc _ = 7.964*((eval n y x/eval b y x)*eval b y x)-0.00045*eval b y x := by ring
         _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  rwa [left]

end
end Riesz10S3.ScalarBivar
