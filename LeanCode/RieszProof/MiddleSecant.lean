import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! A second-derivative comparison for the true exponent-dependent stationarity secant. -/
noncomputable section
namespace Riesz10S3.Middle

private def secError (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - f (-2/3) - (t + 2/3) * (6/5) * (f (1/6) - f (-2/3))

private theorem signs_chord {f : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0.57)
    (hf : ConvexOn ℝ (Set.Iic 0.57) f) :
    if -2/3 ≤ t ∧ t ≤ 1/6 then secError f t ≤ 0 else 0 ≤ secError f t := by
  have ha : (-2/3 : ℝ) ∈ Set.Iic (0.57 : ℝ) := by norm_num
  have hb : (1/6 : ℝ) ∈ Set.Iic (0.57 : ℝ) := by norm_num
  by_cases e1 : t = -2/3
  · subst t; norm_num [secError]
  by_cases e2 : t = 1/6
  · subst t; norm_num [secError]
  split_ifs with h
  · have h₁ := lt_of_le_of_ne h.1 (Ne.symm e1)
    have h₂ := lt_of_le_of_ne h.2 e2
    have hs := (div_le_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)).mp (hf.slope_mono_adjacent ha hb h₁ h₂)
    unfold secError
    nlinarith only [hs]
  · rcases lt_or_gt_of_ne e1 with hlow | hlow
    · have hmid : (-2/3 : ℝ) < 1/6 := by norm_num
      have hs := (div_le_div_iff₀ (sub_pos.mpr hlow) (sub_pos.mpr hmid)).mp
        (hf.slope_mono_adjacent ht hb hlow hmid)
      unfold secError
      nlinarith only [hs]
    · have hhi : (1/6 : ℝ) < t := lt_of_not_ge (fun hle => h ⟨hlow.le, hle⟩)
      have hmid : (-2/3 : ℝ) < 1/6 := by norm_num
      have hs := (div_le_div_iff₀ (sub_pos.mpr hmid) (sub_pos.mpr hhi)).mp
        (hf.slope_mono_adjacent ha ht hmid hhi)
      unfold secError
      nlinarith only [hs]

private theorem secError_compare {f g : ℝ → ℝ} {t M : ℝ} (ht : t ≤ 0.57)
    (hf : ConvexOn ℝ (Set.Iic 0.57) f) (hg : ConvexOn ℝ (Set.Iic 0.57) g)
    (hfg : ConvexOn ℝ (Set.Iic 0.57) (fun s => M * g s - f s)) :
    |secError f t| ≤ M * |secError g t| := by
  have a := signs_chord ht hf
  have b := signs_chord ht hg
  have c := signs_chord ht hfg
  have e : secError (fun s => M * g s - f s) t = M * secError g t - secError f t := by unfold secError; ring
  rw [e] at c
  split_ifs at a b c with h <;> first
    | rw [abs_of_nonpos a, abs_of_nonpos b]; linarith
    | rw [abs_of_nonneg a, abs_of_nonneg b]; linarith

private def hpFun (p : ℝ) (t : ℝ) := (1-t)^(-p)
private def hpDeriv (p : ℝ) (t : ℝ) := p*(1-t)^(-p-1)
private def hpDeriv2 (p : ℝ) (t : ℝ) := p*(p+1)*(1-t)^(-p-2)

private theorem hp_hasDeriv (p t : ℝ) (ht : t < 1) :
    HasDerivAt (hpFun p) (hpDeriv p t) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).rpow_const (p := -p)
    (Or.inl (show (1:ℝ) - t ≠ 0 by linarith)))
  change HasDerivAt (fun u : ℝ => (1-u)^(-p)) (p * (1-t)^(-p-1)) t
  convert h using 1 <;> simp <;> ring

private theorem hp_hasDeriv2 (p t : ℝ) (ht : t < 1) :
    HasDerivAt (hpDeriv p) (hpDeriv2 p t) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).rpow_const (p := -p-1)
    (Or.inl (show (1:ℝ) - t ≠ 0 by linarith))).const_mul p
  change HasDerivAt (fun u : ℝ => p * (1-u)^(-p-1)) (p*(p+1)*(1-t)^(-p-2)) t
  convert h using 1 <;> first | rfl | (simp [show -p - 1 - 1 = -p - 2 by ring]; ring)

private theorem norm_convex {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Iic 0.57) (fun t => c * hpFun p t) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic _) (f' := fun t => c * hpDeriv p t)
    (f'' := fun t => c * hpDeriv2 p t)
  · exact fun t ht => ((hp_hasDeriv p t (by have : t ≤ 0.57 := ht; linarith)).const_mul c).continuousAt.continuousWithinAt
  · exact fun t ht => ((hp_hasDeriv p t (by have : t ≤ 0.57 := interior_subset (s := Set.Iic (0.57 : ℝ)) ht; linarith)).const_mul c).hasDerivWithinAt
  · exact fun t ht => ((hp_hasDeriv2 p t (by have : t ≤ 0.57 := interior_subset (s := Set.Iic (0.57 : ℝ)) ht; linarith)).const_mul c).hasDerivWithinAt
  · intro t ht
    have hh : 0 < 1-t := by have : t ≤ 0.57 := interior_subset (s := Set.Iic (0.57 : ℝ)) ht; linarith
    unfold hpDeriv2
    positivity

private theorem curv_domination {y c M : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hM : c*(1+y)*(2+y)*(0.43:ℝ)^(-y) ≤ M * (25/18) * 2) {t : ℝ} (ht : t ≤ 0.57) :
    c * hpDeriv2 (1+y) t ≤ M * ((25/18) * hpDeriv2 1 t) := by
  have hpos : 0 < 1-t := by linarith
  have hrat := Real.rpow_le_rpow_of_nonpos (show 0 < (0.43 : ℝ) by norm_num)
    (show 0.43 ≤ 1-t by linarith) (neg_nonpos.mpr hy)
  have hp : (1-t)^(-(1+y)-2) = (1-t)^(-y) * (1-t)^(-(1:ℝ)-2) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  unfold hpDeriv2
  rw [hp]
  nlinarith only [mul_le_mul_of_nonneg_right (hM.trans_eq rfl) (Real.rpow_nonneg hpos.le (-(1:ℝ)-2)),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (by linarith only [hy] : 0 ≤ 1+y)) (by linarith only [hy] : 0 ≤ 2+y))
      (sub_nonneg.mpr hrat)) (Real.rpow_nonneg hpos.le (-(1:ℝ)-2))]

private theorem difference_convex {y c M : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hM : c*(1+y)*(2+y)*(0.43:ℝ)^(-y) ≤ M * (25/18) * 2) :
    ConvexOn ℝ (Set.Iic 0.57) (fun t => M * (25/18 * hpFun 1 t) - c * hpFun (1+y) t) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic _)
    (f' := fun t => M * (25/18 * hpDeriv 1 t) - c * hpDeriv (1+y) t)
    (f'' := fun t => M * (25/18 * hpDeriv2 1 t) - c * hpDeriv2 (1+y) t)
  · intro t ht
    have ht' : t < 1 := by have : t ≤ 0.57 := ht; linarith
    exact ((((hp_hasDeriv 1 t ht').const_mul (25/18)).const_mul M).sub
      ((hp_hasDeriv (1+y) t ht').const_mul c)).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t < 1 := by have : t ≤ 0.57 := interior_subset (s := Set.Iic (0.57 : ℝ)) ht; linarith
    exact ((((hp_hasDeriv 1 t ht').const_mul (25/18)).const_mul M).sub
      ((hp_hasDeriv (1+y) t ht').const_mul c)).hasDerivWithinAt
  · intro t ht
    have ht' : t < 1 := by have : t ≤ 0.57 := interior_subset (s := Set.Iic (0.57 : ℝ)) ht; linarith
    exact ((((hp_hasDeriv2 1 t ht').const_mul (25/18)).const_mul M).sub
      ((hp_hasDeriv2 (1+y) t ht').const_mul c)).hasDerivWithinAt
  · intro t ht
    exact sub_nonneg.mpr (curv_domination hy hc hM (interior_subset (s := Set.Iic (0.57 : ℝ)) ht))


def secantDen (y : ℝ) : ℝ := 2*(2:ℝ)^y - 1
def secantScale (y : ℝ) : ℝ := (25/18)*(5/3:ℝ)^y / secantDen y
def secantConstant (y : ℝ) : ℝ := 5/6 / secantDen y + 2/3
def stationarityGamma (y : ℝ) : ℝ := 5 + 7.5 / secantDen y
def stationarityM (y : ℝ) : ℝ := (1+y)*(2+y)/(2*secantDen y)*(500/129:ℝ)^y
def powerSecant (y t : ℝ) : ℝ :=
  secantScale y * (1-t)^(-(1+y)) - secantConstant y - t

theorem secantDen_pos {y : ℝ} (hy : 0 ≤ y) : 0 < secantDen y := by
  unfold secantDen; linarith only [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hy]

private theorem scaled_value {t : ℝ} (ht : t < 1) (y : ℝ) :
    secantScale y * hpFun (1+y) t =
      (25 / 18) / (secantDen y * (1-t)) * ((5/3)/(1-t))^y := by
  have hp : 0 < 1-t := by linarith
  unfold secantScale hpFun
  rw [Real.div_rpow (by norm_num) hp.le, show -(1+y) = -1 + -y by ring,
    Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_neg hp.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem secError_norm {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    secError (fun u => secantScale y * hpFun (1+y) u) t = powerSecant y t := by
  unfold secError powerSecant secantConstant
  dsimp only []
  rw [scaled_value (show (-2/3 : ℝ) < 1 by norm_num) y, scaled_value (show (1/6 : ℝ) < 1 by norm_num) y]
  have e : (5/3:ℝ)/(1- -2/3) = 1 := by norm_num
  have f : (5/3:ℝ)/(1-1/6) = 2 := by norm_num
  rw [e, f, Real.one_rpow]
  unfold hpFun secantDen
  have hd : 2*(2:ℝ)^y-1 ≠ 0 := (secantDen_pos hy).ne'
  field_simp [hd]
  ring

private theorem harmonic_secError {t : ℝ} (ht : t < 1) :
    secError (fun u => (25/18) * hpFun 1 u) t = (t+2/3)*(t-1/6)/(1-t) := by
  simp only [secError, hpFun, Real.rpow_neg_one]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

theorem power_secant_bound {y t : ℝ} (hy : 0 ≤ y) (ht : t ≤ 0.57) :
    |powerSecant y t| ≤ stationarityM y * |(t + 2/3)*(t-1/6)/(1-t)| := by
  have hc : 0 ≤ secantScale y := by have hd := secantDen_pos hy; unfold secantScale; positivity
  have hm : secantScale y*(1+y)*(2+y)*(0.43:ℝ)^(-y) = stationarityM y * (25/18) * 2 := by
    have pp : (500/129:ℝ)^y = (5/3:ℝ)^y * (0.43:ℝ)^(-y) := by
      rw [show (500/129:ℝ) = (5/3)/0.43 by norm_num, Real.div_rpow (by norm_num) (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 0.43)]
      ring
    unfold secantScale stationarityM
    rw [pp]
    ring
  have hv := secError_compare ht (norm_convex (p := 1+y) (by linarith) hc)
    (norm_convex (p := 1) (by norm_num) (c := 25/18) (by norm_num)) (difference_convex hy hc hm.le)
  rw [secError_norm hy, harmonic_secError (by linarith)] at hv
  exact hv
end Riesz10S3.Middle