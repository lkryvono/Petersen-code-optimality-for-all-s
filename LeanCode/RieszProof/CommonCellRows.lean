import RieszProof.MiddleFixedTotals
import RieszProof.VerifiedPowers

/-! Binding the 46 common C8 rows to the actual 45 pair labels and the .485 cap. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments

private def commonType (c : Cell) (i j : Fin 10) : ℕ := ((commonTypes c)[c.lab.tyc i j]?).getD 0
private def commonDomain (c : Cell) (i j : Fin 10) : ℚ × ℚ :=
  (commonDomains[commonType c i j]?).getD (0,0)
private def commonBound (c : Cell) (i j : Fin 10) : ℚ := (commonPrices[commonType c i j]?).getD 0
private def commonTotal (c : Cell) : ℚ :=
  ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i<j), commonBound c i j

private def CommonGeometry (c : Cell) : Prop :=
  0 < denominatorFor c ∧ ∀ i j : Fin 10, i < j →
    commonType c i j < 5 ∧ -0.86 ≤ (commonDomain c i j).1 ∧
    (commonDomain c i j).1 * (denominatorFor c : ℚ) ≤ ((intervalsFor c i j).1 : ℚ) ∧
    (((intervalsFor c i j).2 : ℚ) ≤ (commonDomain c i j).2*(denominatorFor c : ℚ) ∨
      (97/200 : ℚ) ≤ (commonDomain c i j).2)
private instance (c : Cell) : Decidable (CommonGeometry c) := by unfold CommonGeometry; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_common :
    commonCells.all (fun c => decide (CommonGeometry c ∧ 0 < (98/100 : ℚ)*margin c + commonTotal c)) = true := by
  decide +kernel

private theorem geometry_common {c : Cell} (hc : c ∈ commonCells) :
    CommonGeometry c ∧ 0 < (98/100 : ℚ)*margin c + commonTotal c :=
  of_decide_eq_true (List.all_eq_true.mp all_common c hc)

private theorem common_edge_support {c : Cell} (hc : c ∈ commonCells) {X : Cloud}
    (hin : InCell (denominatorFor c) (intervalsFor c) X) {i j : Fin 10} (hij : i<j)
    (hcap : inner ℝ (X i) (X j) ≤ 0.485) :
    -0.86 ≤ inner ℝ (X i) (X j) ∧ (commonBound c i j : ℝ) ≤ censusPrice (inner ℝ (X i) (X j)) := by
  let g := geometry_common hc
  obtain ⟨ht,hl0,hlc,huc⟩ := g.1.2 i j hij
  obtain ⟨hl,hu⟩ := hin i j hij.ne
  have hq : (0 : ℝ) < denominatorFor c := by exact_mod_cast g.1.1
  have hlo : ((commonDomain c i j).1 : ℝ) ≤ inner ℝ (X i) (X j) := by
    apply le_of_mul_le_mul_right _ hq
    have hc' : ((commonDomain c i j).1 : ℝ)*denominatorFor c ≤ ((intervalsFor c i j).1 : ℝ) := by
      exact_mod_cast hlc
    nlinarith only [hc',hl]
  have hhi : inner ℝ (X i) (X j) ≤ ((commonDomain c i j).2 : ℝ) := by
    rcases huc with h | h
    · apply le_of_mul_le_mul_right _ hq
      have hr : ((intervalsFor c i j).2 : ℝ) ≤ ((commonDomain c i j).2 : ℝ)*denominatorFor c := by
        exact_mod_cast h
      nlinarith only [hr,hu]
    · have he := (Rat.cast_le (K:=ℝ)).mpr h
      apply hcap.trans
      norm_num at he ⊢
      linarith only [he]
  have hmin := (Rat.cast_le (K:=ℝ)).mpr hl0
  refine ⟨le_trans ?_ hlo, common_price ⟨_,ht⟩ hlo hhi⟩
  norm_num at hmin ⊢
  linarith only [hmin]

theorem common_dot_lower {c : Cell} (hc : c ∈ commonCells) {X : Cloud}
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (cap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485) :
    ∀ i j : Fin 10, i<j → -0.86 ≤ inner ℝ (X i) (X j) :=
  fun i j hij => (common_edge_support hc hin hij (cap i j hij)).1

private theorem common_aggregate {c : Cell} (hc : c ∈ commonCells) {X : Cloud}
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (cap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485) :
    0 < 0.98*(margin c : ℝ) + dotSum X censusPrice := by
  have e : (commonTotal c : ℝ) = pairSum (fun i j => (commonBound c i j : ℝ)) := by
    unfold commonTotal pairSum
    push_cast
    rfl
  have hp : 0 < (98/100 : ℝ)*margin c + (commonTotal c : ℝ) := by
    have h := (Rat.cast_pos (K:=ℝ)).mpr (geometry_common hc).2
    norm_num at h ⊢
    linarith only [h]
  have hsum := pairSum_le (fun i j hij => (common_edge_support hc hin hij (cap i j hij)).2)
  rw [e] at hp
  unfold dotSum
  linarith only [hp,hsum]

private theorem census_sum (X : Cloud) :
    dotSum X censusPrice = (1-0.98)*dotSum X hVal + 0.88*dotSum X bandVal -
      (1/10^7)*(4775*dotSum X cVal + 37504*(12*dotSum X hVal + (5/12)*dotSum X jVal - dotSum X cVal) +
        10929*dotSum X cubicVal + 114578*dotSum X seventhVal) := by
  have hr (t : ℝ) : censusPrice t = (1-0.98)*hVal t + 0.88*bandVal t -
      (1/10^7)*(4775*cVal t + 37504*(12*hVal t + (5/12)*jVal t - cVal t) +
        10929*cubicVal t + 114578*seventhVal t) := by
    unfold censusPrice hVal jVal cVal bandVal cubicVal seventhVal
    ring
  simp only [dotSum,hr,pairSum_sub,pairSum_add,pairSum_mul_left]

/-- Positivity of the physical fixed target at 0.88 in all 46 common C8 cells. -/
theorem common_target_positive {c : Cell} (hc : c ∈ commonCells) {X : Cloud}
    (hX : IsConfiguration X) (hs : Separated X)
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (cap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) ≤ 0.485)
    (hboost : centroidSq X ≤ 12*harmonicGap X + 5/12*harmonicJ X) :
    0 < Moments.bandTarget 0.88 X := by
  have hagg := common_aggregate hc hin cap
  have hmargin := margin_of_inCell c (nonslab_subset_noncore (List.mem_filter.mp hc).1) X hX.1 hin
  rw [energyE_gap] at hmargin
  have h₃ := cubic_row_nonneg hX
  have h₇ : 0 ≤ powerGap 7 X / seventhMean :=
    div_nonneg (powerGap_nonneg hX.1 7 (by decide)) (by norm_num [seventhMean])
  have hC : 0 ≤ centroidSq X := sq_nonneg _
  rw [census_sum, sum_h hX, sum_j hs, sum_c hX, sum_seventh] at hagg
  rw [band_row_identity]
  linarith only [hagg,hmargin,hboost,h₃,h₇,hC]

end Riesz10S3.Middle
