import RieszProof.BandTarget
import RieszProof.ConformalCentroid
import RieszProof.SmallCore
import RieszProof.MiddleCollarTheorem
import RieszProof.ScalarCertMiddle
import RieszProof.VerifiedPowers
import RieszProof.TailCloud

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP Moments

/-- Actual price paid by a physical dot in the middle interval. -/
def middlePrice (y t : ℝ) := phi (1+y) (3*(1+t)) / h' (1+y)

def theta (y : ℝ) := min 1 (7*y/5)

theorem middle_signs {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) :
    0 < Moments.d (1+y) ∧ 0 < h' (1+y) ∧
      theta y / 300000 ≤ Moments.lam (1+y) / h' (1+y) := by
  let E := (2:ℝ)^(1+y)
  have hu : U (1+y) = ScalarMiddle.U y E := by dsimp [U,ScalarMiddle.U,E]; ring
  have hD : D (1+y) = ScalarMiddle.D y E := by dsimp [D,ScalarMiddle.D,E]; ring
  have hl : Moments.lam (1+y) = ScalarMiddle.lam y E := by rw [Moments.lam,hu]; rfl
  have hd : Moments.d (1+y) = ScalarMiddle.d y E := by
    rw [Moments.d,hD,hl,ScalarMiddle.d]; ring
  have hh : h' (1+y) = ScalarMiddle.hp y E := by
    rw [h',h,hD,hd,hl,ScalarMiddle.hp]
  rw [hd,hh,hl]
  exact (ScalarMiddle.coefficient_bounds lo hi).2

/-- The normalized mixed inequality for a weak competitor; all centroid, coefficient,
and seventh-power payments have been proved. -/
theorem normalized_weak {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) :
    harmonicGap X + (theta y/300000)*powerGap 7 X +
      pairSum (fun i j => middlePrice y (inner ℝ (X i) (X j))) ≤ 0 := by
  have weak := weak_competitor_budget_of_le305 (by linarith : 1 < 1+y) (by linarith) hc hw hn
  have cent := centroid_budget_of_weak_bounds hc (fun i j h => (weak.cap i j h).le)
    weak.harmonic.le weak.centroid.le weak.slack.le (fun u hu => (weak.variance u hu).2.le)
  obtain ⟨hd,hh,hl⟩ := middle_signs lo hi
  have mx := middleCloud (1+y) hc hd.le hh cent
  have gx := div_nonpos_of_nonpos_of_nonneg (Tail.gap_nonpos_of_weak hc hw) hh.le
  have pay := mul_le_mul_of_nonneg_right hl (powerGap_nonneg hc.1 7 (by decide))
  have hsum : (∑ e ∈ edges, phi (1+y) (Moments.shiftedDot X e) / h' (1+y)) =
      pairSum (fun i j => middlePrice y (inner ℝ (X i) (X j))) := by
    simp [edges, sum_sigma, pairSum, filter_lt_eq_Ioi, middlePrice, Moments.shiftedDot]
  rw [←hsum]
  linarith only [mx,gx,pay]

theorem normalized_price_only {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) :
    energyE X - 45/2 + pairSum (fun i j => middlePrice y (inner ℝ (X i) (X j))) ≤ 0 := by
  rw [energyE_gap]
  have ht : 0 ≤ theta y / 300000 := by
    unfold theta
    exact div_nonneg (le_min (by norm_num) (by linarith)) (by norm_num)
  linarith only [normalized_weak lo hi hc hn hw, mul_nonneg ht (powerGap_nonneg hc.1 7 (by decide))]

/-- Physical scalar inequalities for the two unslabbed cores (C6). -/
structure CorePrices (y : ℝ) : Prop where
  p : ∀ t : ℝ, 0.66 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 →
    -0.0096*qP t ≤ middlePrice y t
  deep : ∀ t : ℝ, 0.42 ≤ 3*(1+t) → 3*(1+t) ≤ 0.66 →
    -0.00042*y ≤ (4*t^2+2*t-1)^2/2000 + middlePrice y t
  shallow : ∀ t : ℝ, 3.6504 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 →
    0.00033*y ≤ (4*t^2+2*t-1)^2/2000 + middlePrice y t
  cross : ∀ t : ℝ, 1.98 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 →
    0.000055*y ≤ t^2/100 + middlePrice y t

theorem core_exclusion {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    (prices : CorePrices y) {X : Cloud} (hc : IsConfiguration X)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P)
    (floor : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j)) (hcore : InCore X) :
    Congruent X P := by
  by_contra hn
  have wb := weak_competitor_budget_of_le305 (by linarith : 1 < 1+y) (by linarith) hc hw hn
  have hs := sep_of_weak wb
  have hN := normalized_price_only lo hi hc hn hw
  rcases hcore with hP | ⟨hQ,hdeep⟩
  · rcases le_total 0.0004 (pairSum (fun i j => qP (inner ℝ (X i) (X j)))) with hlarge | hsmall
    · exact (lt_irrefl 0) (p_large_excess hc.1 hP hlarge prices.p hN)
    · have sm := p_small_exclusion hc.1 hs hsmall ((energyE_gap X).trans_lt wb.harmonic)
      change 0.058*frameError X+0.156*centroidBudget X ≤ energyE X-45/2 at sm
      rw [frameError_eq_defect hc, centroidBudget_eq_norm hc.1, energyE_gap] at sm
      change 0.058*frameDefect X+0.156*centroidSq X ≤ harmonicGap X at sm
      linarith only [sm, wb.failure, harmonicJ_nonneg hc]
  · exact (lt_irrefl 0) (q_middle_excess hc.1 hQ hdeep hs floor lo prices.deep prices.shallow prices.cross hN)

theorem config_relabel {X : Cloud} (hc : IsConfiguration X) (σ : Equiv.Perm (Fin 10)) :
    IsConfiguration (X ∘ σ) := ⟨fun i => hc.1 (σ i), hc.2.comp σ.injective⟩

theorem congruent_relabel (X : Cloud) (σ : Equiv.Perm (Fin 10)) :
    Congruent (X ∘ σ) X := ⟨LinearIsometryEquiv.refl ℝ Point, σ, fun _ => rfl⟩

theorem congruent_unlabel {X Y : Cloud} {σ : Equiv.Perm (Fin 10)} (h : Congruent (X ∘ σ) Y) :
    Congruent X Y :=
  let ⟨U, τ, hU⟩ := h
  ⟨U, σ.symm.trans τ, fun i => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using (hU (σ.symm i))⟩

/-- A11. The certified high-dot price and positive noncore margin rule out a
dot of at least 0.485 throughout an ordinary cell. -/
theorem cap_from_prices_of_margin {y c : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hgap : 0.00045 < energyE X-45/2)
    (floor : ∀ i j, i ≠ j → -43/50 ≤ inner ℝ (X i) (X j))
    (hcn : 0 ≤ c)
    (allPrices : ∀ t : ℝ, 0.42 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 → 0 ≤ middlePrice y t+c*t^2)
    (marked : ∀ t : ℝ, 4.455 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 →
      7.964*c-0.00045 ≤ middlePrice y t+c*t^2) :
    ∀ i j, i < j → inner ℝ (X i) (X j) < 0.485 := by
  let t (e : EdgeIndex) := inner ℝ (X e.1) (X e.2)
  have wb := weak_competitor_budget_of_le305 (by linarith : 1 < 1+y) (by linarith) hc hw hn
  have ht₂ : ∑ e ∈ edges, (t e)^2 < 7.964 := by
    rw [edges, sum_sigma]
    change (∑ i, ∑ j ∈ Ioi i, (inner ℝ (X i) (X j))^2) < _
    rw [sum_pair_inner_sq hc]
    linarith only [wb.frame]
  have hx (e : EdgeIndex) (he : e ∈ edges) : 0.42 ≤ 3*(1+t e) ∧ 3*(1+t e) ≤ 4.71 := by
    have hij := mem_Ioi.mp (mem_sigma.mp he).2
    dsimp [t]
    constructor <;> linarith only [floor e.1 e.2 hij.ne,wb.cap _ _ hij]
  have hN := normalized_price_only lo hi hc hn hw
  have eSum : (∑ e ∈ edges, middlePrice y (t e)) =
      pairSum (fun i j => middlePrice y (inner ℝ (X i) (X j))) := by
    simp only [edges,sum_sigma,pairSum,filter_lt_eq_Ioi,t]
  intro i j hij
  exact ordinary_cap edges (fun e => middlePrice y (t e)) t hcn hgap ht₂
    (eSum ▸ hN) le_rfl
    (fun e he => allPrices _ (hx e he).1 (hx e he).2)
    (fun e he ht => marked _ (by linarith only [ht]) (hx e he).2)
    ⟨i,j⟩ (mem_sigma.mpr ⟨mem_univ _,mem_Ioi.mpr hij⟩)

theorem cap_from_prices {y c : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hcell : InOrdinaryCell X)
    (floor : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j))
    (hcn : 0 ≤ c)
    (allPrices : ∀ t : ℝ, 0.42 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 → 0 ≤ middlePrice y t+c*t^2)
    (marked : ∀ t : ℝ, 4.455 ≤ 3*(1+t) → 3*(1+t) ≤ 4.71 →
      7.964*c-0.00045 ≤ middlePrice y t+c*t^2) :
    ∀ i j, i < j → inner ℝ (X i) (X j) < 0.485 := by
  obtain ⟨cell, hm, hmargin⟩ := CellCert.ordinary_margin hc.1 hcell
  have hmin : (62214615/137438953472:ℚ) ≤ CellCert.margin cell := by
    simpa using (List.all_eq_true.mp CellCert.margin_minima.2.1 cell hm)
  have hminR : (62214615/137438953472:ℝ) ≤ (CellCert.margin cell:ℝ) := by
    have hc' := (Rat.cast_le (K:=ℝ)).mpr hmin
    norm_num at hc' ⊢
    exact hc'
  have hgap : 0.00045 < energyE X-45/2 := by linarith only [hminR,hmargin]
  exact cap_from_prices_of_margin lo hi hc hn hw hgap (fun i j h => (floor i j h).le) hcn allPrices marked

theorem bandTarget_pair_formula (a : ℝ) (X : Cloud) :
    Moments.bandTarget a X = harmonicGap X + a * (powerGap 7 X/300000 + pairSum (fun i j =>
      let t := inner ℝ (X i) (X j)
      ((3*(1+t))^6/62500-0.0106)*qP t)) := by
  have h (t : ℝ) : Moments.bandSummand (3*(1+t)) = ((3*(1+t))^6/62500-0.0106)*qP t := by
    unfold Moments.bandSummand Moments.L qP
    ring
  simp only [Moments.bandTarget, edges, sum_sigma, pairSum, filter_lt_eq_Ioi, Moments.shiftedDot, h]

theorem target_nonpositive {y a : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7)
    {X : Cloud} (hc : IsConfiguration X) (hn : ¬Congruent X P)
    (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (ha : a ≤ theta y)
    (price : ∀ i j, i < j →
      let t := inner ℝ (X i) (X j)
      a * (((3*(1+t))^6/62500-0.0106) * qP t) ≤ middlePrice y t) :
    Moments.bandTarget a X ≤ 0 := by
  have hs := pairSum_le price
  rw [pairSum_mul_left] at hs
  have hm := mul_le_mul_of_nonneg_right ha (div_nonneg (powerGap_nonneg hc.1 7 (by decide)) (by norm_num : (0:ℝ) ≤ 300000))
  rw [bandTarget_pair_formula]
  linarith only [normalized_weak lo hi hc hn hw,hs,hm]

end Riesz10S3.Middle
