import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Scalar estimates for the harmonic collar and the middle Riesz intervals. -/

namespace Riesz10S3.Middle

open Finset

/-- The tensor identity and the two lower-band budgets imply (C5), on full support. -/
theorem lower_margin {y H F C W tensorSq : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 0.18) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (htensor : 0 ≤ tensorSq)
    (hgram : 625 / 81 * H = tensorSq + 2 * F + 73 / 36 * C + 2 * W - 25 / 18)
    (hhermite : H ≤ y * (0.05 * F - 0.008 * W))
    (hband : H ≤ 0.0213 * y * W) : H ≤ 639 / 377090 := by
  nlinarith only [hhermite, hband, mul_nonneg hy htensor, mul_nonneg hy hC,
    mul_nonneg (sub_nonneg.mpr hy') hH, hy', congrArg (y * ·) hgram]

/-- The harmonic collar forces the aligned squared Gram error to vanish. -/
theorem collar_gram_eq_zero {H F rSq : ℝ} (hr : 0 ≤ rSq)
    (hclose : rSq / 400 ≤ H) (hframe : F ≤ rSq) (hsmall : H ≤ 0.000255 * F) :
    rSq = 0 := by
  linarith

/-- The larger-error branch in the Petersen core pays the entire pointwise price. -/
theorem p_core_strict {H U price R : ℝ} (hU : 0.0004 ≤ U)
    (hcore : U ≤ 100 * H + 1 / 82000) (hprice : -0.0096 * U ≤ price)
    (hmixed : H + price ≤ R) : 0 < R := by
  linarith

/-- The three Q-core prices have multiplicities 10, 10, and 25. -/
theorem q_core_strict {y R : ℝ} (hy : 0.005 ≤ y)
    (h : 10 * (-0.00042 * y) + 10 * (0.00033 * y) + 25 * (0.000055 * y) -
      3 / 25000000 ≤ R) : 0 < R := by
  linarith

/-- Strict positivity transfers from the tested target to every smaller positive weight. -/
theorem target_pos {H B θ b : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ) (hθb : θ ≤ b)
    (hpositive : 0 < H + b * B) : 0 < H + θ * B := by
  exact (mul_pos_iff_of_pos_left (lt_of_lt_of_le hθ hθb)).mp (by
    nlinarith only [mul_pos hθ hpositive, mul_nonneg (sub_nonneg.mpr hθb) hH])

/-- One retained column, with class size n and positive share a, in (C2). -/
theorem column_payment {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (z Y : ℝ) :
    z * Y - n * z ^ 2 / (4 * a) ≤ a * (Y ^ 2 / n) := by
  field_simp
  nlinarith only [sq_nonneg (2 * a * Y - n * z)]

/-- Summing the completed squares while retaining the triangle surplus. -/
theorem column_payments {ι : Type*} (cols : Finset ι) (Y z n : ι → ℝ)
    {H m δ a : ℝ} (ha : 0 < a) (hn : ∀ i ∈ cols, 0 < n i)
    (hshare : m + δ + ∑ i ∈ cols, Y i ^ 2 / n i ≤ H) :
    (1 - a) * H + a * (m + δ) + (∑ i ∈ cols, z i * Y i) -
      (∑ i ∈ cols, n i * z i ^ 2 / (4 * a)) ≤ H := by
  have hsum := Finset.sum_le_sum (s := cols)
    (fun i hi => column_payment ha (hn i hi) (z i) (Y i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hshare ha.le]

/-- Weak competition is impossible if a pair at or above the cutoff pays the full cap price. -/
theorem ordinary_cap {ι : Type*} (pairs : Finset ι) (v t : ι → ℝ)
    {H R c : ℝ} (hc : 0 ≤ c) (hm : 0.00045 < H)
    (hframe : ∑ i ∈ pairs, t i ^ 2 < 7.964)
    (hnormal : H + (∑ i ∈ pairs, v i) ≤ R) (hweak : R ≤ 0)
    (hprice : ∀ i ∈ pairs, 0 ≤ v i + c * t i ^ 2)
    (hcap : ∀ i ∈ pairs, 0.485 ≤ t i → 7.964 * c - 0.00045 ≤ v i + c * t i ^ 2)
    (i : ι) (hi : i ∈ pairs) : t i < 0.485 := by
  by_contra! h
  have hsum := (hcap i hi h).trans (Finset.single_le_sum hprice hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_left hframe.le hc, hm, hnormal, hweak]

/-- The S2 projected-frame slacks make a single lower bound with both marked roots. -/
theorem s2_slack {a b δ : ℝ} (ha : 12.4 < a) (hb : 12.4 < b)
    (hδ : 8 / 25000 + (a + b) / 40000 ≤ δ) : 0.00094 < δ := by
  linarith

/-- The two path patterns in EP3P2P2 count disjoint sets of triangles. -/
theorem ep3p2p2_slack {δ : ℝ} (hδ : (24 + 6) / 20000 ≤ δ) : 0.0015 ≤ δ := by
  linarith

/-- The Hermite budget after the second stationary-centroid improvement (C3--C5). -/
theorem lower_hermite_budget {H F C J W A B L y : ℝ}
    (hy : 0 ≤ y) (hF : 0 ≤ F) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hW : 0 ≤ W)
    (hL : 0.13 * y ≤ L) (hA : A ≤ 0.05 * y) (hB : B ≤ 1.175 * L)
    (hbudget : H + L * J ≤ A * F + B * C)
    (hcentroid : C ≤ 0.65 * J) (hweight : (54 / 205) * W ≤ J) :
    H ≤ y * (0.05 * F - 0.008 * W) := by
  nlinarith only [hbudget, mul_nonneg (sub_nonneg.mpr hA) hF,
    mul_nonneg (sub_nonneg.mpr hB) hC,
    mul_nonneg (le_trans (mul_nonneg (by norm_num) hy) hL) (sub_nonneg.mpr hcentroid),
    mul_nonneg (sub_nonneg.mpr hL) hJ, mul_nonneg hy (sub_nonneg.mpr hweight),
    mul_nonneg hy hW]

/-- The first application of the stationary-centroid bound yields the improved LP budgets. -/
theorem lower_intermediate_bounds {H F C A B L J y : ℝ}
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hy : y ≤ 0.18) (hA : A ≤ 0.05 * y) (hB : B ≤ 1.175 * L)
    (hbudget : H + L * J ≤ A * F + B * C) (hcentroid : C ≤ 0.68 * J)
    (hlp : 0.313 * C + 0.238 * F < H + 1 / 6) :
    H ≤ 0.009 * F ∧ F < 0.728 ∧ C < 0.555 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith only [hbudget, hlp, hF, hC, mul_nonneg (sub_nonneg.mpr hA) hF,
      mul_nonneg (sub_nonneg.mpr hB) hC, mul_nonneg hL (sub_nonneg.mpr hcentroid),
      mul_nonneg hL hJ, mul_nonneg (sub_nonneg.mpr hy) hF]

/-- The exact polynomial price and the original cell margin exclude the deepest slab. -/
theorem s0_strict {ι : Type*} (pairs : Finset ι) (v t : ι → ℝ) {H R : ℝ}
    (hm : 1686695499 / 137438953472 ≤ H) (ht : ∑ i ∈ pairs, t i ^ 2 < 7.964)
    (hv : ∀ i ∈ pairs, -(0.00152 * t i ^ 2) ≤ v i)
    (hmixed : H + ∑ i ∈ pairs, v i ≤ R) : 0 < R := by
  have hsum := Finset.sum_le_sum hv
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  linarith only [hsum, hm, ht, hmixed]

/-- The S1 weighted margin pays the seventh moment and the centroid. -/
theorem s1_strict {H m a e c P7 C vSum R : ℝ}
    (ha : a ≤ 1) (he : e ≤ 0) (hc : 0 ≤ c) (hm : m ≤ H) (hP7 : 0 ≤ P7)
    (hC : 0 ≤ C) (hprice : 0 < vSum + a * H + e * P7 - c * C + (1 - a) * m)
    (hmixed : H + vSum ≤ R) : 0 < R := by
  nlinarith only [hprice, hmixed, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hm),
    mul_nonpos_of_nonpos_of_nonneg he hP7, mul_nonneg hc hC]

/-- Bounds on the ratio in the directional Cauchy estimate, using its endpoint tangent. -/
theorem stationary_ratio {C J γ μ M k c u g : ℝ}
    (hJ : 0 ≤ J) (hμ : 0 ≤ μ) (hu : μ ≤ u) (hC : C ≤ c)
    (hg : 0 < g) (hγ : g ≤ γ) (hk : 0 ≤ k)
    (hend : 2.75 * M ^ 2 * (8 * u + c) ≤ k * (g + u) ^ 2)
    (hslope : 2 * k * (g + u) ≤ 22 * M ^ 2)
    (hstationary : C * (γ + μ) ^ 2 ≤ (2.75 * M ^ 2 * (8 * μ + C)) * J) :
    C ≤ k * J := by
  have hbound : 2.75 * M ^ 2 * (8 * μ + C) ≤ k * (γ + μ) ^ 2 := by
    nlinarith only [hend, mul_nonneg hk (sq_nonneg (μ - u)),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hslope),
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hC),
      mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hγ)
        (show 0 ≤ γ + g + 2 * μ by linarith))]
  exact le_of_mul_le_mul_right (by
    nlinarith only [hstationary, mul_le_mul_of_nonneg_right hbound hJ])
    (sq_pos_of_pos (show 0 < γ + μ by linarith))

theorem collar_stationary_centroid {C J γ μ : ℝ} (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (hu : μ ≤ 3.34) (hC : C ≤ 1.07) (hγ : 12.4 ≤ γ)
    (hstat : C * (γ + μ) ^ 2 ≤ (2.75 * 1.03 ^ 2 * (8 * μ + C)) * J) : C ≤ J / 3 := by
  linarith only [stationary_ratio (k := 1 / 3) hJ hμ hu hC (by norm_num) hγ
    (by norm_num) (by norm_num) (by norm_num) hstat]

theorem lower_stationary_centroid_first {C J γ μ : ℝ} (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (hu : μ ≤ 3.34) (hC : C ≤ 1.07) (hγ : 10.9 ≤ γ)
    (hstat : C * (γ + μ) ^ 2 ≤ (2.75 * 1.33 ^ 2 * (8 * μ + C)) * J) :
    C ≤ 0.68 * J := by
  exact stationary_ratio hJ hμ hu hC (by norm_num) hγ (by norm_num)
    (by norm_num) (by norm_num) hstat

theorem lower_stationary_centroid_second {C J γ μ : ℝ} (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (hu : μ ≤ 3.24) (hC : C ≤ 0.555) (hγ : 10.9 ≤ γ)
    (hstat : C * (γ + μ) ^ 2 ≤ (2.75 * 1.33 ^ 2 * (8 * μ + C)) * J) :
    C ≤ 0.65 * J := by
  exact stationary_ratio hJ hμ hu hC (by norm_num) hγ (by norm_num)
    (by norm_num) (by norm_num) hstat

/-- The full-support part of A13, from (C3), the directional estimate (C4),
the scalar coefficient inequalities, and the cubic moment identity. -/
theorem lower_margin_from_stationarity {H F C A B L J W y γ μ tensorSq : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 0.18) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hW : 0 ≤ W) (htensor : 0 ≤ tensorSq)
    (hF0 : F < 0.927) (hC0 : C < 1.07) (hμ : 0 ≤ μ) (hγ : 10.9 ≤ γ)
    (hdir : (μ - 2.5) ^ 2 ≤ 3 * F / 4)
    (hstat : C * (γ + μ) ^ 2 ≤ (2.75 * 1.33 ^ 2 * (8 * μ + C)) * J)
    (hL : 0.13 * y ≤ L) (hA : A ≤ 0.05 * y) (hB : B ≤ 1.175 * L)
    (hbudget : H + L * J ≤ A * F + B * C)
    (hlp : 0.313 * C + 0.238 * F < H + 1 / 6) (hweight : (54 / 205) * W ≤ J)
    (hband : H ≤ 0.0213 * y * W)
    (hgram : 625 / 81 * H = tensorSq + 2 * F + 73 / 36 * C + 2 * W - 25 / 18) :
    H ≤ 639 / 377090 ∧ C ≤ 0.65 * J := by
  have hfirst := lower_stationary_centroid_first hJ hμ
    (by nlinarith only [hF0, hdir, sq_nonneg (μ - 3.34)]) hC0.le hγ hstat
  obtain ⟨_, hF', hC'⟩ := lower_intermediate_bounds hF hC hJ
    (le_trans (mul_nonneg (by norm_num) hy) hL) hy' hA hB hbudget hfirst hlp
  have hsecond := lower_stationary_centroid_second hJ hμ
    (by nlinarith only [hF', hdir, sq_nonneg (μ - 3.24)]) hC'.le hγ hstat
  exact ⟨lower_margin hy hy' hH hC htensor hgram
    (lower_hermite_budget hy hF hC hJ hW hL hA hB hbudget hsecond hweight) hband, hsecond⟩

/-- Paying the charged Taylor quadratic in the small Petersen chord neighborhood. -/
theorem chord_charge {F C H n uSq farSq : ℝ} (hn : 0 < n)
    (hlower : 2.454 * n ≤ uSq) (hupper : farSq ≤ 1.705 * n)
    (hsecond : -(0.27 * n) + 0.6186 * uSq - 0.7285 * farSq ≤ H - 0.108 * F - 0.234 * C) :
    0.108 * F + 0.234 * C < H := by
  linarith

/-- The LP and the local core inequality put the Q Gram inside the local theorem's radius. -/
theorem q_collar_radius {H F rSq : ℝ} (hcore : rSq ≤ 250 * (H + 3 / 25000000))
    (hclose : F ≤ rSq) (hsmall : H ≤ 0.000255 * F) : rSq < 1 / 22500 := by
  linarith

/-- The low and high exponent arguments for S2 cover the junction. -/
theorem s2_window_cover {y : ℝ} : y ≤ 1 / 7 ∨ 0.14 ≤ y := by
  by_contra! h
  linarith

/-- Cauchy--Schwarz over one vertex class, including an empty class by totalized division. -/
theorem retained_column {ι : Type*} (rows : Finset ι) (entry : ι → ℝ) :
    (∑ i ∈ rows, entry i) ^ 2 / rows.card ≤ ∑ i ∈ rows, entry i ^ 2 := by
  simpa using rows.sq_sum_div_le_sum_sq_div entry (g := fun _ => (1 : ℝ)) (by simp)

/-- From individual rooted squares and a separate triangle surplus to the row-price inequality. -/
theorem retained_payments {ι κ : Type*} (cols : Finset ι) (rows : ι → Finset κ)
    (entry : ι → κ → ℝ) (z : ι → ℝ) {H m δ a : ℝ} (ha : 0 < a)
    (hn : ∀ i ∈ cols, 0 < ((rows i).card : ℝ))
    (hs : m + δ + (∑ i ∈ cols, ∑ j ∈ rows i, entry i j ^ 2) ≤ H) :
    (1 - a) * H + a * (m + δ) + (∑ i ∈ cols, z i * ∑ j ∈ rows i, entry i j) -
      (∑ i ∈ cols, (rows i).card * z i ^ 2 / (4 * a)) ≤ H := by
  exact column_payments cols _ _ _ ha hn ((add_le_add le_rfl (Finset.sum_le_sum
    (fun i _ => retained_column (rows i) (entry i)))).trans hs)

end Riesz10S3.Middle
