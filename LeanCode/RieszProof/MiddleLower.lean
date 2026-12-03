import RieszProof.MiddleCollar
import CAP.Schema.LP.Sphere3

/-! The cubic division identity on ten-point clouds and its consequence for the
lower band of ordinary cells. -/

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP

def cubicMoment (X : Cloud) : ℝ := ∑ i : Fin 10, ∑ j : Fin 10, inner ℝ (X i) (X j) ^ 3
def divisionWeight (t : ℝ) : ℝ := qP t / (1 - t)
def divisionSum (X : Cloud) : ℝ := pairSum (fun i j => divisionWeight (inner ℝ (X i) (X j)))

theorem cubicMoment_nonneg {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) : 0 ≤ cubicMoment X := by
  have h1 := CAP.LP.M1_nonneg X
  have h3 := CAP.LP.M3_nonneg X hx
  simp only [sum_sub_distrib, ← mul_sum] at h1 h3
  unfold cubicMoment
  linarith only [h1, h3]

private theorem cubic_division {t : ℝ} (ht : t < 1) :
    (625 / 81) * (pot t - 1 / 2) =
      2 * t ^ 3 + 4 * t ^ 2 + (73 / 18) * t + 2 * divisionWeight t - 2 / 81 := by
  unfold pot divisionWeight qP
  rw [show 2 - 2 * t = 2 * (1 - t) by ring]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

theorem unordered_frame {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) :
    frameError X = 2 * pairSum (fun i j => inner ℝ (X i) (X j) ^ 2) - 15 := by
  have eqn := sum_all_eq_diag (fun i j => inner ℝ (X i) (X j) ^ 2)
    (fun i j => congrArg (· ^ 2) (real_inner_comm (X j) (X i)))
  simp only [real_inner_self_eq_norm_sq, hx, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at eqn
  linarith only [eqn, frame_eq_pair_squares hx]

theorem cubic_budget_identity {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) (hs : Separated X) :
    (625 / 81) * (energyE X - 45 / 2) = cubicMoment X + 2 * frameError X +
      73 / 36 * centroidBudget X + 2 * divisionSum X - 25 / 18 := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  have eqn := pairSum_congr (fun i j hij => cubic_division (t := t i j) ((hs i j hij.ne).trans (by norm_num)))
  simp only [pairSum_mul_left, pairSum_sub, pairSum_add, pairSum_const] at eqn
  have h3 := sum_all_eq_diag (fun i j => t i j ^ 3) (fun i j => congrArg (· ^ 3) (real_inner_comm (X j) (X i)))
  have hd (i : Fin 10) : t i i = 1 := by simp [t, real_inner_self_eq_norm_sq, hx]
  simp only [hd, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h3
  have he : energyE X = pairSum (fun i j => pot (t i j)) := energyE_eq_pot X hx
  have hf : frameError X = 2 * pairSum (fun i j => t i j ^ 2) - 15 := unordered_frame hx
  change _ = (∑ i, ∑ j, t i j ^ 3) + 2 * frameError X + 73 / 36 * (10 + 2 * pairSum t) +
    2 * pairSum (fun i j => divisionWeight (t i j)) - 25 / 18
  linarith only [eqn, h3, he, hf]

/-- Once the full-support lower bound (C5) holds, only the fourteen fixed rows and EP5P2
can occur among the original eighty registered noncore cells. -/
theorem surviving_lower_cells {X : Cloud} (hx : ∀ i, ‖X i‖ = 1)
    (hcell : InSlab X ∨ InOrdinaryCell X) (hH : energyE X - 45 / 2 ≤ 639 / 377090) :
    ∃ c ∈ CellCert.noncore, (c ∈ CellCert.lowerFixed ∨ c = .EP5P2) ∧
      (CellCert.margin c : ℝ) ≤ energyE X - 45 / 2 := by
  obtain ⟨c,hc,hm⟩ := CellCert.noncore_margin hx hcell
  have hb : (CellCert.margin c : ℝ) ≤ ((639 / 377090 : ℚ) : ℝ) := by
    norm_num
    linarith only [hm, hH]
  have hr : CellCert.margin c ≤ 639 / 377090 := Rat.cast_le.mp hb
  have inv := List.all_eq_true.mp CellCert.lower_band_inventory.2.2.2 c hc
  refine ⟨c,hc,?_,hm⟩
  simpa [hr] using inv

end Riesz10S3.Middle