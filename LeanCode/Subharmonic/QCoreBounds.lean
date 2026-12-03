import Subharmonic.QCoreGeometry

noncomputable section
namespace Subharmonic.QCore
open S3N10 hiding E4

theorem Shell.contacts {b : Bool} {z y : ℝ} (hs : Shell b z y) : contact y ∧ z < 1 ∧ y < 1 := by
  cases hs <;> constructor
  all_goals first | (unfold contact; apply mul_eq_zero.mpr; right; nlinarith only [CellQ.sqrt5_sq]) |
    (unfold contact; norm_num) | (constructor <;> linarith [CellQ.sqrt5_lt, CellQ.sqrt5_gt])

theorem outer_pos {b : Bool} {z y : ℝ} (hs : Shell b z y) :
    0 < cleared outer z y (outerRate b z y) := by
  cases hs with
  | between lo hi => exact outerCross z (by linarith) (by linarith)
  | deep lo hi => exact outerDeep z (by linarith) (by linarith) _ (by linarith [CellQ.sqrt5_lt]) (by linarith [CellQ.sqrt5_gt])
  | shallow lo hi => exact outerShallow z (by linarith) (by linarith) _ (by linarith [CellQ.sqrt5_gt]) (by linarith [CellQ.sqrt5_lt])

theorem inner_pos {b : Bool} {z y : ℝ} (hs : Shell b z y) (he : (z-y)^2 ≤ 1/(29^2*8)) :
    0 < cleared innerModel z y (13/1250) := by
  have hn : -(0.0122) ≤ z-y ∧ z-y ≤ 0.0122 :=
    abs_le.mp (abs_le_of_sq_le_sq (by linarith only [he] : (z-y)^2 ≤ 0.0122^2) (by norm_num))
  cases hs with
  | between _ _ => exact innerModelCross z (by linarith) (by linarith)
  | deep _ _ =>
    exact innerModelDeep z (by linarith [CellQ.sqrt5_lt]) (by linarith [CellQ.sqrt5_gt]) _
      (by linarith [CellQ.sqrt5_lt]) (by linarith [CellQ.sqrt5_gt])
  | shallow _ _ =>
    exact innerModelShallow z (by linarith [CellQ.sqrt5_gt]) (by linarith [CellQ.sqrt5_lt]) _
      (by linarith [CellQ.sqrt5_gt]) (by linarith [CellQ.sqrt5_lt])

/-- Strict pointwise gain wherever the Gram entry differs from its contact. -/
theorem pointwise {m : Model} {z y L : ℝ} (hz : z < 1) (hy : y < 1)
    (hs : slopeNum m y = 0) (hp : 0 < cleared m z y L) :
    0 ≤ g m z - g m y + m.eta*((z-y)^2*L) ∧
      (z ≠ y → 0 < g m z - g m y + m.eta*((z-y)^2*L)) := by
  have id := interpolation (L := L) m hz hy hs
  have hd : 0 < denom z y := by unfold denom; positivity
  have hn := mul_nonneg (sq_nonneg (z-y)) hp.le
  have hn' := nonneg_of_mul_nonneg_left (id.symm ▸ hn) hd
  constructor
  · linarith only [hn']
  · intro hne
    have h := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hp
    have ht := pos_of_mul_pos_left (id.symm ▸ h) hd.le
    linarith only [ht]

theorem choose_model {X : Cloud} (hx : UnitCloud X) (hin : InCell 100 ivQ X)
    (hd : DeepIs codeC5C5 X) (hf : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j))
    (hc : Capped X) :
    ∃ (m : Model) (L : Fin 10 → Fin 10 → ℝ),
      (m = outer ∨ m = innerModel) ∧
      CellP.pairSum (fun i j => err X i j * L i j) ≤ H X ∧
      ∀ i j, i < j →
        0 ≤ g m (z X i j) - g m (refZ i j) + m.eta*(err X i j * L i j) ∧
        (z X i j ≠ refZ i j → 0 < g m (z X i j) - g m (refZ i j) + m.eta*(err X i j * L i j)) := by
  have shell := shell_of_cell hx hin hd hf hc
  by_cases far : 1/29^2 ≤ rsq X
  · refine ⟨outer, fun i j => outerRate (cross i j) (z X i j) (refZ i j), Or.inl rfl, ?_, ?_⟩
    · have id := CellP.pairSum_congr (fun i j hij => penalty_eq (shell i j hij))
      have hsum := N10Cert.Q.core X hx hin
      change CellP.pairSum _ ≤ H X + 3/25000000 at hsum
      have hL : ∀ i j, err X i j * outerRate (cross i j) (z X i j) (refZ i j) =
          err X i j * penaltyRate (cross i j) (z X i j) (refZ i j) -
          (8*(3/25000000)*29^2) * err X i j := fun i j => by unfold outerRate; ring
      simp only [hL, CellP.pairSum_sub, CellP.pairSum_mul_left, id]
      unfold rsq at far
      linarith only [hsum, far]
    · intro i j hij
      obtain ⟨hc', hz, hy⟩ := (shell i j hij).contacts
      exact pointwise hz hy (outer_slope hc') (outer_pos (shell i j hij))
  · refine ⟨innerModel, fun _ _ => 13/1250, Or.inr rfl, ?_, ?_⟩
    · have h := uniform_harmonic hx hin hd
      unfold rsq at h
      simpa only [mul_comm (err X _ _) (13/1250), CellP.pairSum_mul_left] using
        (show (13/1250)*CellP.pairSum (err X) ≤ H X by linarith only [h])
    · intro i j hij
      obtain ⟨hc', hz, hy⟩ := (shell i j hij).contacts
      have hsingle := CellP.pairSum_single_le (F := err X) (fun _ _ _ => sq_nonneg _) hij
      unfold rsq at far
      exact pointwise hz hy (innerModel_slope hc') (inner_pos (shell i j hij) (by
        change err X i j ≤ _
        linarith only [far, hsingle]))

end Subharmonic.QCore
