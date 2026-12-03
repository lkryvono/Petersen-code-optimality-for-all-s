import PowerLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Analytic comparisons for the shifted inner products in Theorem 1. -/

noncomputable section
namespace Riesz10S3.Moments

/-- Rescale the four rational seed bounds to all the powers used in the paper. -/
theorem powerComparison {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i)
    (seeds : ∀ j, j < 4 → 0 ≤ Petersen.PowerLift.momentGap s z (2 / 7) j 0)
    (n : ℕ) (hn : 7 ≤ n) :
    15 + 30 * (7 / 2 : ℝ) ^ n ≤ ∑ i ∈ s, ((7 / 2 : ℝ) * z i) ^ n := by
  have h := Petersen.PowerLift.fourToAll s z hz (2 / 7) (by norm_num) seeds (n - 7) 0 (by decide)
  change 0 ≤ (∑ i ∈ s, (z i)^(n-7) * (z i)^7) -
    15 * ((2/7 : ℝ)^(n-7) * (2/7)^7) - 30 * ((1:ℝ)^(n-7) * 1^7) at h
  simp only [← pow_add, Nat.sub_add_cancel hn, one_pow, mul_one] at h
  have mul_contact : (7 / 2 : ℝ)^n * (2 / 7 : ℝ)^n = 1 := by
    norm_num [← mul_pow]
  simp only [mul_pow, ← Finset.mul_sum]
  nlinarith only [mul_contact, mul_nonneg (show 0 ≤ (7 / 2 : ℝ)^n by positivity) h]

/-- Consequences of failure of the fixed Hermite comparison (R) and the
unmarked harmonic LP estimate. All quantities use unordered pairs. -/
theorem weakBudget {H J C F : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hfailed : H + 0.13 * J < 0.058 * F + 0.156 * C)
    (hunmarked : 0.313 * C + 0.238 * F - 1 / 6 < H) :
    0.157 * C + 0.180 * F < 1 / 6 ∧ H < 26 / 157 ∧ J < 1.28 ∧
    C < 1.07 ∧ F < 0.927 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A marked edge supplies enough LP slack to contradict failure of (R). -/
theorem excludeMarked {H J C F : ℝ} (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hfailed : H + 0.13 * J < 0.058 * F + 0.156 * C) :
    ¬ (0.313 * C + 0.238 * F < H) := by
  linarith

/-- Nonnegativity along all open-interval boosts bounds the discriminant:
continuity at the endpoints places the vertex in the open interval. -/
theorem boostDiscriminant {H a v : ℝ} (ha : 0 < a) (hH : H < a)
    (hboost : ∀ b ∈ Set.Ioo (-1:ℝ) 1, 0 ≤ H + b*v + a*b^2) :
    v^2 ≤ 4*a*H := by
  have hclosed : IsClosed {b : ℝ | 0 ≤ H + b*v + a*b^2} :=
    isClosed_le continuous_const (by fun_prop)
  have hall : Set.Icc (-1:ℝ) 1 ⊆ {b : ℝ | 0 ≤ H + b*v + a*b^2} :=
    (closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)) ▸ closure_minimal (fun b hb => hboost _ hb) hclosed
  have bounds : -2*a < v ∧ v < 2*a :=
    ⟨by linarith [show 0 ≤ H + 1*v + a*1^2 from @hall 1 ⟨by norm_num, le_rfl⟩],
     by linarith [show 0 ≤ H + (-1)*v + a*(-1)^2 from @hall (-1) ⟨le_rfl, by norm_num⟩]⟩
  have vertex := hboost (-v / (2*a)) ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [bounds.2]),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [bounds.1])⟩
  field_simp at vertex
  nlinarith only [vertex]

/-- The rational coefficient comparison for Cauchy--Schwarz in (2). -/
theorem centroidCoefficients {μ : ℝ} (hμ : μ ≤ 3.34) :
    99.6/(12*(0.36)^2) + (12/5)*2.75*(8*μ+1.07) < (12.5+μ)^2 := by
  nlinarith only [hμ, sq_nonneg (μ-3.34)]

theorem sqrtCauchy {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt (a*x) + Real.sqrt (b*y))^2 ≤ (a+b)*(x+y) := by
  have h :
      (Real.sqrt a * Real.sqrt x + Real.sqrt b * Real.sqrt y)^2 ≤
      ((Real.sqrt a)^2+(Real.sqrt b)^2)*((Real.sqrt x)^2+(Real.sqrt y)^2) := by
    nlinarith only [sq_nonneg (Real.sqrt a * Real.sqrt y - Real.sqrt b * Real.sqrt x)]
  simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hx, Real.sq_sqrt hy,
    Real.sqrt_mul ha, Real.sqrt_mul hb] using h

/-- Weighted Cauchy--Schwarz converts the directional boost estimate (2)
to the centroid budget used by the mixed certificate. -/
theorem centroidBudget {μ H J C : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ ≤ 3.34)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (hdir : 0.36 * (12.5+μ) * Real.sqrt C ≤ Real.sqrt (99.6*H) +
      0.36 * Real.sqrt (2.75*(8*μ+1.07)*J)) : C ≤ 12*H + (5/12)*J := by
  have cs := sqrtCauchy (show 0 ≤ (99.6:ℝ)/12 by norm_num)
    (show 0 ≤ 0.36^2*(12/5)*2.75*(8*μ+1.07) by positivity)
    (show 0 ≤ 12*H by positivity) (show 0 ≤ (5/12)*J by positivity)
  have hroot : Real.sqrt (0.36^2*(12/5)*2.75*(8*μ+1.07)*((5/12)*J)) =
      0.36*Real.sqrt (2.75*(8*μ+1.07)*J) := by
    rw [show 0.36^2*(12/5)*2.75*(8*μ+1.07)*((5/12)*J) = 0.36^2*(2.75*(8*μ+1.07)*J) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.36)]
  rw [hroot, show 99.6/12*(12*H) = 99.6*H by ring] at cs
  have he := (pow_le_pow_left₀ (by positivity) hdir 2).trans cs
  simp only [mul_pow, Real.sq_sqrt hC] at he
  have hc : 99.6 / 12 + 0.36^2*(12/5)*2.75*(8*μ+1.07) ≤ 0.36^2*(12.5+μ)^2 := by
    nlinarith only [centroidCoefficients hμ]
  exact le_of_mul_le_mul_left (he.trans (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 12*H+(5/12)*J))) (by positivity)

/-- Contact equations for the mixed Hermite interpolant in 1, v, v², f₁. -/
theorem contactCoefficients {B C D R s₁ s₂ : ℝ}
    (h₁ : 2 * B + D = s₁) (hv : B - C + D = R)
    (h₂ : 2 * B - 4 * C + 4 * D = s₂) :
    B = 2 * R - s₂ / 2 ∧ D = s₁ - 4 * R + s₂ ∧ C = s₁ - 3 * R + s₂ / 2 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The certified seventh-power interpolant and its exact polynomial remainder. -/
theorem seventhRemainder (x : ℝ) (hx : x ≠ 6) :
    let v := 2 * (x - 1) / 5
    let L := (x - 1)^2 * (x - 7 / 2)^2
    let B := 383.4375 + 52.5*x + 0.25*x^2 - 3*x^3 - x^4
    x^7 = 1 - 19303.7890625 * v - 12905.859375 * v^2 +
      38642.578125 * (5 / (6 - x) - 1) + L / (6 - x) * B := by
  dsimp
  field_simp [sub_ne_zero.mpr hx.symm]
  ring

def v (x : ℝ) : ℝ := 2 * (x - 1) / 5
def L (x : ℝ) : ℝ := (x - 1)^2 * (x - 7 / 2)^2
def B (x : ℝ) : ℝ := 383.4375 + 52.5*x + 0.25*x^2 - 3*x^3 - x^4
def f (p x : ℝ) : ℝ := (5 / (6 - x)) ^ p
def D (p : ℝ) : ℝ := p + 4 + (2*p - 4)*2^p
def U (p : ℝ) : ℝ := p + 3 + (p - 3)*2^p
def lam (p : ℝ) : ℝ := U p / 12905.859375
def h (p : ℝ) : ℝ := (10/3) * (D p - 38642.578125 * lam p)
def d (p : ℝ) : ℝ := (3/5) * ((D p - p)/2 - 19303.7890625 * lam p)
def h' (p : ℝ) : ℝ := h p - 12 * d p

private theorem twoTangent (p : ℝ) :
    2 + 2 * Real.log 2 * (p-1) ≤ (2 : ℝ)^p := by
  have hpow := Real.rpow_add (by norm_num : (0:ℝ) < 2) 1 (p-1)
  rw [show 1+(p-1)=p by ring, Real.rpow_one, Real.rpow_def_of_pos (by norm_num) (p-1)] at hpow
  nlinarith only [hpow, Real.add_one_le_exp (Real.log 2 * (p-1))]

private def normalizedU (p : ℝ) := p - 3 + (p+3)*(2:ℝ)^(-p)

private theorem normalizedU_deriv (p : ℝ) :
    HasDerivAt normalizedU (1 + (1 - (p+3)*Real.log 2)*(2:ℝ)^(-p)) p := by
  convert! ((hasDerivAt_id p).sub_const 3).add (((hasDerivAt_id p).add_const 3).mul
    (((hasDerivAt_id p).neg).const_rpow (by norm_num : (0:ℝ) < 2))) using 1
  change 1 + (1 - (p + 3)*Real.log 2) * (2:ℝ)^(-p) =
    1 + (1*(2:ℝ)^(-p)+(p+3)*(Real.log 2*(-1)*(2:ℝ)^(-p)))
  ring

private theorem normalizedU_increasing : StrictMonoOn normalizedU (Set.Ici 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun x _ => (normalizedU_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (normalizedU_deriv x).hasDerivWithinAt) ?_
  intro x hx
  have hnum : 0 < (2:ℝ)^x + 1 - (x+3)*Real.log 2 := by
    nlinarith only [twoTangent x, Real.log_two_lt_d9,
      mul_nonneg (sub_nonneg.mpr (show 1 ≤ x from interior_subset hx))
        (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  field_simp
  linarith only [hnum]

/-- The coefficient of the seventh-power comparison is strictly positive on
the entire open exponent half-line. -/
theorem lambda_pos {p : ℝ} (hp : 1 < p) : 0 < lam p := by
  have hincr := normalizedU_increasing (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hp.le) hp
  norm_num [normalizedU, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hincr
  field_simp at hincr
  exact div_pos (by simpa only [U, zero_mul, add_comm] using hincr) (by norm_num)

/-- Positivity of the normalizing denominator in the first Hermite comparison. -/
theorem D_pos {p : ℝ} (hp : 1 < p) : 0 < D p := by
  have hU : 0 < U p := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 12905.859375)).mp (lambda_pos hp)
  unfold U at hU
  unfold D
  nlinarith only [hU, twoTangent p, mul_nonneg (sub_nonneg.mpr hp.le)
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9]), hp]

def firstA (p : ℝ) : ℝ := 27*U p / (125 * D p)
def firstB (p : ℝ) : ℝ := 9*((26*p-68)*2^p+16*p+68)/(500*D p)
def firstL (p : ℝ) : ℝ := 2^p * (p-1)*p*(p+1)*(p+2)/(80*D p)*(5/8:ℝ)^(p-1)

theorem firstL_pos {p : ℝ} (hp : 1 < p) : 0 < firstL p := by
  have hD := D_pos hp
  unfold firstL
  have hp₀ : 0 < p := by linarith
  positivity

def interp (p x : ℝ) : ℝ :=
  1 + (p - D p)/2 * v x - U p * (v x)^2 + D p * (5/(6-x) - 1)

/-- Confluent Newton remainder away from the two contacts. At a contact the
mixed comparison only uses its product with the vanishing polynomial L. -/
def K (p x : ℝ) : ℝ := (6 - x) * (f p x - interp p x) / L x

private theorem contact_one (p : ℝ) : f p 1 = interp p 1 := by
  norm_num [f, interp, v, Real.one_rpow]

private theorem contact_seven_halves (p : ℝ) : f p (7/2) = interp p (7/2) := by
  norm_num [f, interp, v, D, U]
  ring

private theorem mixedRemainder (p x : ℝ) (hx : x ≠ 6) :
    f p x = interp p x + L x / (6-x) * K p x := by
  by_cases hL : L x = 0
  · have contacts : x = 1 ∨ x = 7/2 := by simpa [L, mul_eq_zero, sub_eq_zero] using hL
    simpa [hL] using (contacts.elim (fun eq => eq ▸ contact_one p)
      (fun eq => eq ▸ contact_seven_halves p) : f p x = interp p x)
  · unfold K
    field_simp [hL, sub_ne_zero.mpr hx.symm]
    ring

private theorem mixedPair (p x : ℝ) (hx : x ≠ 6) :
    f p x - lam p * x^7 =
      (1 - lam p) + ((p - D p)/2 + 19303.7890625 * lam p) * v x +
      (D p - 38642.578125 * lam p) * (5/(6-x) - 1) +
      L x / (6-x) * (K p x - lam p * B x) := by
  rw [mixedRemainder p x hx, seventhRemainder x hx]
  unfold interp v L B lam
  ring

/-- Summing both Hermite remainders over the 45 pairs yields (M). Here H and C
are specified by the harmonic energy and the first-moment identity. -/
theorem mixedIdentity {ι : Type*} (s : Finset ι) (x : ι → ℝ) (p H C : ℝ)
    (hcard : s.card = 45) (hx : ∀ i ∈ s, x i ≠ 6)
    (hH : (∑ i ∈ s, 5/(6-x i)) - 75 = 10/3 * H)
    (hC : (∑ i ∈ s, v (x i)) - 30 = 3/5 * C) :
    (∑ i ∈ s, f p (x i)) - 15 - 30 * 2^p =
      lam p * ((∑ i ∈ s, (x i)^7) - 15 - 30 * (7/2 : ℝ)^7) +
      h p * H - d p * C +
      ∑ i ∈ s, L (x i)/(6-x i) * (K p (x i) - lam p * B (x i)) := by
  have hsum := Finset.sum_congr rfl fun i hi => mixedPair p (x i) (hx i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  rw [sub_eq_iff_eq_add.mp hH, sub_eq_iff_eq_add.mp hC] at hsum
  simp only [h, d, lam, D, U] at hsum ⊢
  linear_combination hsum

def phi (p x : ℝ) : ℝ :=
  L x * ((41 - 6*x)*(K p x - lam p * B x) - d p / 6) / ((6-x)*(41-6*x))

def j (x : ℝ) : ℝ := (2/5)*L x / ((6-x)*(41-6*x))

private theorem priceIdentity (p x : ℝ) (hx : x < 6) :
    phi p x = L x / (6-x) * (K p x - lam p * B x) - (5/12)*d p*j x := by
  unfold phi j
  field_simp [show 6-x ≠ 0 by linarith, show 41-6*x ≠ 0 by linarith]
  ring

/-- Paying the centroid bound in the mixed identity gives the normalized
comparison used by every middle cell (Blueprint A7). -/
theorem middleComparison {ι : Type*} (s : Finset ι) (x : ι → ℝ) (p H C G Δ : ℝ)
    (hx : ∀ i ∈ s, x i < 6) (hd : 0 ≤ d p) (hh : 0 < h' p)
    (hcentroid : C ≤ 12 * H + (5/12) * ∑ i ∈ s, j (x i))
    (hid : G = lam p * Δ + h p * H - d p * C +
      ∑ i ∈ s, L (x i)/(6-x i) * (K p (x i) - lam p * B (x i))) :
    H + (lam p / h' p) * Δ + ∑ i ∈ s, phi p (x i) / h' p ≤ G / h' p := by
  have hsum := Finset.sum_congr rfl fun i hi => priceIdentity p (x i) (hx i hi)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hdivide : (∑ i ∈ s, phi p (x i) / h' p) = (∑ i ∈ s, phi p (x i)) / h' p := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hdivide, le_div_iff₀ hh]
  simp only [add_mul, div_mul_cancel₀ _ hh.ne', mul_right_comm (lam p / h' p) Δ (h' p)]
  unfold h'
  nlinarith only [hid, hsum, mul_le_mul_of_nonneg_left hcentroid hd]

/-- The four coefficient bounds of A4 turn (R) into strict excess for positive
centroid or frame error. -/
theorem strictOfFixedComparison {H J C F A B l : ℝ}
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hnonzero : 0 < F + C) (hl : 0 < l)
    (hA : A < 0.058) (hB : B < 0.156) (hAl : A < 0.329*l) (hBl : B < 1.175*l)
    (hfixed : 0.058*F+0.156*C ≤ H+0.13*J) :
    0 < H - A*F - B*C + l*J := by
  by_cases hlarge : 0.13 ≤ l
  · rcases lt_or_eq_of_le hF with hf | hf
    · nlinarith only [hfixed, mul_pos (sub_pos.mpr hA) hf, mul_nonneg (sub_nonneg.mpr hB.le) hC,
        mul_nonneg (sub_nonneg.mpr hlarge) hJ]
    · nlinarith only [hfixed, mul_pos (sub_pos.mpr hB) (show 0 < C by linarith),
        mul_nonneg (sub_nonneg.mpr hA.le) hF, mul_nonneg (sub_nonneg.mpr hlarge) hJ]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hlarge)) hH,
      mul_le_mul_of_nonneg_left hfixed hl.le, mul_nonneg (sub_nonneg.mpr hAl.le) hF,
      mul_nonneg (sub_nonneg.mpr hBl.le) hC, mul_pos hl hnonzero,
      mul_nonneg hl.le hF, mul_nonneg hl.le hC]

/-- The exceptional zero-frame, zero-centroid case of A4 uses the strict
harmonic bound off the two endpoint orbits, or the strictly positive J at Q. -/
theorem strictOfVanishingMoments {H J l : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hl : 0 < l) (hnonzero : 0 < H ∨ 0 < J) : 0 < H + l*J := by
  rcases hnonzero with hh | hj
  · exact add_pos_of_pos_of_nonneg hh (mul_nonneg hl.le hJ)
  · exact add_pos_of_nonneg_of_pos hH (mul_pos hl hj)

end Riesz10S3.Moments
