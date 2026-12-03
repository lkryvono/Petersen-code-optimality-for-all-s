import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Transfer of strict finite-sum comparisons from resolvents to signed Riesz powers.
We use the equivalent half-line integral for fractional powers. The rational
changes of parameter preserve positivity and allow zero chord lengths on
the negative-exponent branch. -/

namespace Subharmonic.Beta

open Set MeasureTheory
open scoped Topology BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def psi (a z : ℝ) : ℝ := z / (1 - a * z)

def gap (f : ℝ → ℝ) (x q : ι → ℝ) : ℝ := ∑ i, (f (x i) - f (q i))

/-- A continuous nonnegative integrand which is positive at an interior point
has strictly positive mass. -/
private theorem integral_pos_on_open {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : IntegrableOn f s) (hc : ContinuousOn f s) (hn : ∀ t ∈ s, 0 ≤ f t)
    {t : ℝ} (ht : t ∈ s) (hp : 0 < f t) : 0 < ∫ u in s, f u := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hs.measurableSet hn) hf).2
  exact Measure.measure_pos_of_mem_nhds volume <| Filter.inter_mem
    ((hc.continuousAt (hs.mem_nhds ht)).eventually_ne hp.ne') (hs.mem_nhds ht)

/-- Integrating a finite sum of power integrands preserves the sign and strictness
of its pointwise comparisons. -/
private theorem power_gap_pos {b : ℝ} (hb : b ∈ Ioo 0 1) (x q : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i, 0 ≤ q i)
    (hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gap (Real.rpowIntegrand₀₁ b t) x q)
    (hp : ∃ t ∈ Ioi (0 : ℝ), 0 < gap (Real.rpowIntegrand₀₁ b t) x q) :
    0 < gap (fun z => z ^ b) x q :=
  let hxi i := Real.integrableOn_rpowIntegrand₀₁_Ioi hb (hx i)
  let hqi i := Real.integrableOn_rpowIntegrand₀₁_Ioi hb (hq i)
  let hdi i := (hxi i).sub (hqi i)
  let hi := integrable_finsetSum Finset.univ (fun i _ => hdi i)
  let hc := continuousOn_finsetSum Finset.univ (fun i _ =>
    (Real.continuousOn_rpowIntegrand₀₁ hb (hx i)).sub
      (Real.continuousOn_rpowIntegrand₀₁ hb (hq i)))
  let hpos := hp.elim fun t ⟨ht, hst⟩ =>
    integral_pos_on_open isOpen_Ioi hi hc hn ht hst
  have hmass : (∫ t in Ioi (0 : ℝ), gap (Real.rpowIntegrand₀₁ b t) x q) =
      gap (fun z => z ^ b) x q * (∫ t in Ioi 0, Real.rpowIntegrand₀₁ b t 1) := by
    calc
      _ = ∑ i, ∫ t in Ioi 0, (Real.rpowIntegrand₀₁ b t (x i) -
            Real.rpowIntegrand₀₁ b t (q i)) :=
        integral_finsetSum (f := fun i t => Real.rpowIntegrand₀₁ b t (x i) -
          Real.rpowIntegrand₀₁ b t (q i)) _ (fun i _ => hdi i)
      _ = _ := by simp [gap, integral_sub (hxi _) (hqi _),
                    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hb (hx _),
                    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hb (hq _), Finset.sum_mul, sub_mul]
  pos_of_mul_pos_left (hmass ▸ hpos) (Real.integral_rpowIntegrand₀₁_one_pos hb).le

private theorem neg_integrand_diff {p t z y : ℝ} (ht : 0 < t) (hz : z ≤ 1) (hy : y ≤ 1) :
    Real.rpowIntegrand₀₁ p t (1 - y) - Real.rpowIntegrand₀₁ p t (1 - z) =
      (t ^ p / (1 + t)^2) * (psi (1 / (1 + t)) z - psi (1 / (1 + t)) y) := by
  have hd (u : ℝ) (hu : u ≤ 1) : 0 < 1 - 1 / (1+t) * u := by
    nlinarith [div_mul_cancel₀ (1 : ℝ) (show 1+t ≠ 0 by linarith),
      mul_pos (show 0 < 1/(1+t) by positivity) ht,
      mul_nonneg (show 0 ≤ 1/(1+t) by positivity) (sub_nonneg.mpr hu)]
  unfold Real.rpowIntegrand₀₁ psi
  field_simp (disch := first | positivity | linarith)
  ring

private theorem pos_integrand_diff {p t z y : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t)
    (hz : z < 1) (hy : y < 1) :
    Real.rpowIntegrand₀₁ p t (1 - z)⁻¹ - Real.rpowIntegrand₀₁ p t (1 - y)⁻¹ =
      (t ^ (p-1) * t / (1 + t)^2) * (psi (t / (1 + t)) z - psi (t / (1 + t)) y) := by
  have hd (u : ℝ) (hu : u < 1) : 0 < 1 - t / (1+t) * u := by
    nlinarith [div_lt_one (show 0 < 1+t by linarith) |>.mpr (show t < 1+t by linarith),
      mul_nonneg (show 0 ≤ t/(1+t) by positivity) (sub_nonneg.mpr hu.le)]
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (inv_nonneg.mpr (sub_nonneg.mpr hz.le)),
    Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (inv_nonneg.mpr (sub_nonneg.mpr hy.le))]
  unfold psi
  have htz := mul_pos ht (sub_pos.mpr hz)
  have hty := mul_pos ht (sub_pos.mpr hy)
  field_simp (disch := first | positivity | nlinarith)
  ring

/-- All resolvent gaps are nonnegative and at least one is strictly positive. -/
def StrictResolventGap (x q : ι → ℝ) : Prop :=
  (∀ a ∈ Ioo (0 : ℝ) 1, 0 ≤ gap (psi a) x q) ∧
    ∃ a ∈ Ioo (0 : ℝ) 1, 0 < gap (psi a) x q

/-- Strict negative-exponent transfer. The endpoints `z=1` represent collisions. -/
theorem negative_power {p : ℝ} (hp : p ∈ Ioo 0 1) (x q : ι → ℝ)
    (hx : ∀ i, x i ≤ 1) (hq : ∀ i, q i ≤ 1) (h : StrictResolventGap x q) :
    0 < gap (fun z => -((1-z)^p)) x q :=
  have heq (t : ℝ) (ht : 0 < t) :
      gap (Real.rpowIntegrand₀₁ p t) (fun i => 1-q i) (fun i => 1-x i) =
        t ^ p / (1+t)^2 * gap (psi (1/(1+t))) x q := by
    simp only [gap, Finset.mul_sum, neg_integrand_diff ht (hx _) (hq _)]
  have hnp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      0 ≤ gap (Real.rpowIntegrand₀₁ p t) (fun i => 1-q i) (fun i => 1-x i) :=
    heq t ht ▸ mul_nonneg (by have := mem_Ioi.mp ht; positivity)
      (h.1 _ ⟨by exact one_div_pos.mpr (by linarith [mem_Ioi.mp ht]),
        (div_lt_one (by linarith [mem_Ioi.mp ht])).mpr (by linarith [mem_Ioi.mp ht])⟩)
  have hsp : ∃ t ∈ Ioi (0:ℝ), 0 < gap (Real.rpowIntegrand₀₁ p t)
      (fun i => 1-q i) (fun i => 1-x i) := by
    obtain ⟨a, ⟨ha, ha'⟩, hpos⟩ := h.2
    let t := (1-a)/a
    have ht : 0 < t := div_pos (sub_pos.mpr ha') ha
    have hparam : 1/(1+t) = a := by dsimp [t]; field_simp (disch := first | positivity | linarith); ring
    exact ⟨t, ht, heq t ht ▸ mul_pos (by positivity) (hparam.symm ▸ hpos)⟩
  by simpa only [gap, neg_sub_neg] using power_gap_pos hp _ _ (fun i => sub_nonneg.mpr (hq i))
       (fun i => sub_nonneg.mpr (hx i)) hnp hsp

/-- Strict positive-exponent transfer on distinct sites. -/
theorem positive_power {p : ℝ} (hp : p ∈ Ioo 0 1) (x q : ι → ℝ)
    (hx : ∀ i, x i < 1) (hq : ∀ i, q i < 1) (h : StrictResolventGap x q) :
    0 < gap (fun z => (1-z)^(-p)) x q :=
  have heq (t : ℝ) (ht : 0 < t) :
      gap (Real.rpowIntegrand₀₁ p t) (fun i => (1-x i)⁻¹) (fun i => (1-q i)⁻¹) =
        (t ^ (p-1) * t / (1+t)^2) * gap (psi (t/(1+t))) x q := by
    simp only [gap, Finset.mul_sum, pos_integrand_diff hp ht (hx _) (hq _)]
  have hnp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      0 ≤ gap (Real.rpowIntegrand₀₁ p t) (fun i => (1-x i)⁻¹) (fun i => (1-q i)⁻¹) :=
    heq t ht ▸ mul_nonneg (by have := mem_Ioi.mp ht; positivity)
      (h.1 _ ⟨div_pos ht (by linarith [mem_Ioi.mp ht]),
        (div_lt_one (by linarith [mem_Ioi.mp ht])).mpr (by linarith)⟩)
  have hsp : ∃ t ∈ Ioi (0:ℝ), 0 < gap (Real.rpowIntegrand₀₁ p t)
      (fun i => (1-x i)⁻¹) (fun i => (1-q i)⁻¹) := by
    obtain ⟨a, ⟨ha, ha'⟩, hpos⟩ := h.2
    let t := a/(1-a)
    have ht : 0 < t := div_pos ha (sub_pos.mpr ha')
    have hparam : t/(1+t) = a := by dsimp [t]; field_simp (disch := first | positivity | linarith); ring
    exact ⟨t, ht, heq t ht ▸ mul_pos (by positivity) (hparam.symm ▸ hpos)⟩
  by simpa only [gap, Real.inv_rpow (sub_nonneg.mpr (hx _).le),
       Real.inv_rpow (sub_nonneg.mpr (hq _).le), Real.rpow_neg (sub_nonneg.mpr (hx _).le),
       Real.rpow_neg (sub_nonneg.mpr (hq _).le)] using
       power_gap_pos hp _ _ (fun i => inv_nonneg.mpr (sub_nonneg.mpr (hx i).le))
         (fun i => inv_nonneg.mpr (sub_nonneg.mpr (hq i).le)) hnp hsp

private lemma denom_pos {z a : ℝ} (hz : z < 1) (ha : a ∈ Icc (0:ℝ) 1) :
    0 < 1-a*z :=
  if h : a = 0 then by simp [h]
  else by nlinarith [mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h)) (sub_pos.mpr hz), ha.2]

private lemma psi_continuous {z : ℝ} (hz : z < 1) :
    ContinuousOn (fun a => psi a z) (Icc (0:ℝ) 1) :=
  continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
    (fun _ ha => (denom_pos hz ha).ne')

private lemma log_integral {z : ℝ} (hz : z < 1) :
    (∫ a in Ioo (0:ℝ) 1, psi a z) = -Real.log (1-z) :=
  have hderiv (a : ℝ) (ha : a ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => -Real.log (1-u*z)) (psi a z) a := by
    simpa [psi, neg_div, Pi.neg_def] using (((((hasDerivAt_id a).mul_const z).const_sub 1).log
      ((denom_pos hz (by simpa using ha)).ne')).neg)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((psi_continuous hz).intervalIntegrable_of_Icc zero_le_one)
  by simpa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using hft

/-- The logarithmic comparison follows by integrating on the open unit interval
with respect to Lebesgue measure. -/
theorem logarithmic (x q : ι → ℝ) (hx : ∀ i, x i < 1) (hq : ∀ i, q i < 1)
    (h : StrictResolventGap x q) : 0 < gap (fun z => -Real.log (1-z)) x q :=
  let hxi i := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((psi_continuous (hx i)).intervalIntegrable_of_Icc zero_le_one)
  let hqi i := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((psi_continuous (hq i)).intervalIntegrable_of_Icc zero_le_one)
  let hi := integrable_finsetSum Finset.univ (fun i _ => (hxi i).sub (hqi i))
  let hc := continuousOn_finsetSum Finset.univ (fun i _ =>
    ((psi_continuous (hx i)).sub (psi_continuous (hq i))).mono Ioo_subset_Icc_self)
  have hpos := h.2.elim fun a ⟨ha, hpa⟩ => integral_pos_on_open isOpen_Ioo hi hc h.1 ha hpa
  have heq : (∫ a in Ioo (0:ℝ) 1, gap (psi a) x q) = gap (fun z => -Real.log (1-z)) x q :=
    calc
      _ = ∑ i, ∫ a in Ioo (0:ℝ) 1, (psi a (x i) - psi a (q i)) :=
        integral_finsetSum (f := fun i a => psi a (x i) - psi a (q i)) _
          (fun i _ => (hxi i).sub (hqi i))
      _ = _ := by simp only [gap, integral_sub (hxi _) (hqi _), log_integral (hx _),
                        log_integral (hq _)]
  heq ▸ hpos

end
end Subharmonic.Beta


