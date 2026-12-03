import Subharmonic.Basic
import Subharmonic.PCoreCert
import Subharmonic.Mean
import S3N10.CellP
import Certificates.CellP.Bound

/-! The section 5 Petersen-cell inequality follows by summing the certified
pair inequality and applying the original harmonic penalty and three moments. -/
noncomputable section

namespace Subharmonic.PCore

open Finset
open S3N10 hiding E4
open S3N10.CellP hiding pairSum

/-- The fixed second/fourth-energy gate throughout the original Petersen cell. -/
theorem gate {x : Cloud} (hc : CoreP) (hx : UnitCloud x) (hin : InCell 100 ivP x)
    (h6 : 45 * (241/9216) ≤ zSum x (fun v => v^6)) :
    45/2500 < 55/8 * H x - (Subharmonic.E4 x - 49/4) := by
  let t (i j : Fin 10) := inner ℝ (x i) (x j)
  have bound (i j : Fin 10) (hij : i < j) :
      1/2499 ≤ 4.10 * (w (t i j) - 1/2) + regular (t i j) - (w (t i j))^2 := by
    obtain ⟨lo, hi⟩ := hin i j hij.ne
    norm_num [ivP] at lo hi
    exact pair_bound _ (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have summed := pairSum_le bound
  have penalty : CellP.pairSum (fun i j => qP (t i j)) ≤
      100 * (energyE x - 45/2) + 1/82000 := hc x hx hin
  have penpos : 0 ≤ CellP.pairSum (fun i j => qP (t i j)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => qP_nonneg _
  have he : energyE x = CellP.pairSum (fun i j => w (t i j)) := energyE_eq_pot x hx
  have he4 : Subharmonic.E4 x = CellP.pairSum (fun i j => (w (t i j))^2) := by
    simp only [Subharmonic.E4, zSum, Subharmonic.pairSum, CellP.pairSum, filter_lt_eq_Ioi]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      congr 2
      unfold Subharmonic.w z w t
      ring
  have first : CellP.pairSum t = (Riesz10S3.centroidSq x - 10) / 2 := by
    simpa only [CellP.pairSum, filter_lt_eq_Ioi] using Riesz10S3.sum_pair_inner_of_unit hx
  have second : CellP.pairSum (fun i j => (t i j)^2) = (Riesz10S3.frameDefect x + 15) / 2 := by
    simpa only [CellP.pairSum, filter_lt_eq_Ioi] using Riesz10S3.sum_pair_inner_sq_of_unit hx
  have sixth : 45 * (241/9216) ≤ CellP.pairSum (fun i j => ((1+t i j)/2)^6) := by
    simpa only [CellP.pairSum, filter_lt_eq_Ioi, zSum, Subharmonic.pairSum, z, t] using h6
  have hcent : 0 ≤ Riesz10S3.centroidSq x := sq_nonneg _
  have hframe := Riesz10S3.frameDefect_nonneg x
  have hu (a : ℝ) : u a = (1/100) * qP a - 1/(45*8200000) := rfl
  simp only [regular, hu, pairSum_sub, pairSum_add, pairSum_mul_left, pairSum_const] at summed
  unfold H
  linarith only [summed, penalty, penpos, he, he4, first, second, sixth, hcent, hframe]

/-- Instantiate the original harmonic CAP certificate and the sixth
Cohn--Woo comparison for the cloud in question. -/
theorem certified_gate (cw : CohnWoo) {x : Cloud} (hx : UnitCloud x) (hin : InCell 100 ivP x) :
    45/2500 < 55/8 * H x - (Subharmonic.E4 x - 49/4) := by
  have h6 := cw x hx 6 (by decide) (by decide)
  have href := Ordinary.refMean_eq 6
  have hrat : Ordinary.refMean 6 = 241/9216 := by decide +kernel
  rw [hrat] at href
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at href
  unfold delta at h6
  exact gate N10Cert.P.core hx hin (by linarith only [h6, href])

/-- info: 'Subharmonic.PCore.certified_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Subharmonic.PCore.certified_gate

end Subharmonic.PCore
