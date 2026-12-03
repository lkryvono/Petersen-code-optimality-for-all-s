import RieszProof.MiddlePCore
import RieszProof.CellCertCover

/-! The endpoint collar assembled with the registered harmonic margins and both
reference-cell certificates. -/

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP

def centroidBudget (X : Cloud) : ℝ := 10 + 2 * pairSum (fun i j => inner ℝ (X i) (X j))
def weightSum (X : Cloud) : ℝ := pairSum (fun i j => collarWeight (inner ℝ (X i) (X j)))

theorem centroidBudget_eq_norm {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) :
    centroidBudget X = ‖∑ i, X i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  have h := sum_all_eq_diag (fun i j => inner ℝ (X i) (X j)) (fun i j => real_inner_comm _ _)
  simpa [centroidBudget, real_inner_self_eq_norm_sq, hx] using h.symm

private theorem pair_func_perm (f : ℝ → ℝ) (X : Cloud) (σ : Equiv.Perm (Fin 10)) :
    pairSum (fun i j => f (inner ℝ ((X ∘ σ) i) ((X ∘ σ) j))) = pairSum (fun i j => f (inner ℝ (X i) (X j))) :=
  pairSum_perm (fun i j => f (inner ℝ (X i) (X j))) (fun i j => by rw [real_inner_comm (X i) (X j)]) σ

private theorem frame_perm {X : Cloud} (hx : ∀ i, ‖X i‖ = 1) (σ : Equiv.Perm (Fin 10)) :
    frameError (X ∘ σ) = frameError X := by
  rw [frame_eq_pair_squares (X := X ∘ σ) (fun i => hx (σ i)), frame_eq_pair_squares hx]
  simp only [Function.comp_apply]
  congr 1
  calc ∑ i, ∑ j, inner ℝ (X (σ i)) (X (σ j)) ^ 2 =
      ∑ i, ∑ j, inner ℝ (X (σ i)) (X j) ^ 2 :=
        sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => inner ℝ (X (σ i)) (X j) ^ 2)
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, inner ℝ (X i) (X j) ^ 2)

theorem weightSum_nonneg {X : Cloud} (hs : Separated X) : 0 ≤ weightSum X := by
  unfold weightSum pairSum
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j hj
  have hu := hs i j (mem_filter.mp hj).2.ne
  have hd : 0 ≤ 5 * (1 - inner ℝ (X i) (X j)) * (23 - 18 * inner ℝ (X i) (X j)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hd

private theorem q_equality_forces_weight_pos {X : Cloud} (hX : IsConfiguration X)
    (hQ : fro (coordM X * (coordM X).transpose - dataQ.Gs) = 0) (hs : Separated X) :
    0 < weightSum X := by
  have hsqr := q_gram_sum hX.1
  rw [hQ] at hsqr
  have hpair := pairSum_single_le (F := fun i j => (inner ℝ (X i) (X j) - gQc i j) ^ 2)
    (fun i j _ => sq_nonneg _) (i := 0) (j := 5) (by decide)
  change 0 = 2 * pairSum _ at hsqr
  have hzero : (inner ℝ (X 0) (X 5) - gQc 0 5) ^ 2 ≤ 0 := by linarith only [hsqr, hpair]
  have href : gQc 0 5 = 0 := by unfold gQc; norm_num; decide
  rw [href, sub_zero] at hzero
  have he : inner ℝ (X 0) (X 5) = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (le_antisymm hzero (sq_nonneg _))
  have hp (i j : Fin 10) (hij : i < j) : 0 ≤ collarWeight (inner ℝ (X i) (X j)) := by
    have hu := hs i j hij.ne
    apply div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have bound := pairSum_single_le hp (i := 0) (j := 5) (by decide)
  rw [he] at bound
  exact lt_of_lt_of_le (by norm_num [collarWeight, qP]) bound

/-- A9. From the collar stationarity estimate, the LP budget and the first
Hermite comparison, every weak competitor in the separated cover is Petersen. -/
theorem collar_classify {X : Cloud} (hX : IsConfiguration X) (hs : Separated X)
    {A B L : ℝ} (hL : 0 < L) (hA : A ≤ 0.000255) (hB : B ≤ 1.175 * L)
    (hhermite : energyE X - 45 / 2 + L * weightSum X ≤ A * frameError X + B * centroidBudget X)
    (hlp : 0.313 * centroidBudget X + 0.238 * frameError X < energyE X - 45 / 2 + 1 / 6)
    (hstat : centroidBudget X ≤ weightSum X / 3) : Congruent X P := by
  have hF : 0 ≤ frameError X := fro_nonneg _
  have hC : 0 ≤ centroidBudget X := (centroidBudget_eq_norm hX.1).ge.trans' (sq_nonneg _)
  have hJ := weightSum_nonneg hs
  have hpay : energyE X - 45 / 2 + 0.6 * (L * weightSum X) ≤ 0.000255 * frameError X := by
    nlinarith only [hhermite, mul_le_mul_of_nonneg_right hA hF,
      mul_le_mul_of_nonneg_right hB hC, mul_le_mul_of_nonneg_left hstat hL.le, mul_nonneg hL.le hJ]
  have hsmall : energyE X - 45 / 2 ≤ 0.000255 * frameError X := by linarith only [hpay, mul_nonneg hL.le hJ]
  have hex : energyE X - 45 / 2 ≤ 0.00018 := by linarith only [hC, hsmall, hlp]
  obtain ⟨σ,hdom⟩ := middle_cover X hX.1 hs
  let Y := X ∘ σ
  have hy : IsConfiguration Y := ⟨fun i => hX.1 (σ i), hX.2.comp σ.injective⟩
  have hsep : Separated Y := fun i j hij => hs _ _ (fun h => hij (σ.injective h))
  have hE : energyE Y = energyE X := energyE_comp_perm X σ
  have hf : frameError Y = frameError X := frame_perm hX.1 σ
  have hc : centroidBudget Y = centroidBudget X :=
    congrArg (10 + 2 * ·) (pair_func_perm id X σ)
  have hj : weightSum Y = weightSum X := pair_func_perm collarWeight X σ
  have ncore : (InSlab Y ∨ InOrdinaryCell Y) → False := by
    intro h
    obtain ⟨c, hc', hmargin⟩ := CellCert.noncore_margin hy.1 h
    have hnum := of_decide_eq_true (List.all_eq_true.mp CellCert.margin_minima.1 c hc')
    have hm : ((10013889 / 34359738368 : ℚ) : ℝ) ≤ (CellCert.margin c : ℝ) := Rat.cast_le.mpr hnum
    norm_num at hm
    linarith only [hm, hmargin, hE, hex]
  rcases hdom with hslab | ⟨_, hord | hp | hq⟩
  · exact False.elim (ncore (Or.inl hslab.2))
  · exact False.elim (ncore (Or.inr hord))
  · have he' := p_collar_congruent hy hp hsep (hE ▸ hex) (by simpa only [hE, hf] using hsmall)
      (show centroidBudget Y ≤ weightSum Y / 3 by rw [hc, hj]; exact hstat)
    obtain ⟨U, τ, h⟩ := he'
    refine ⟨U, σ.symm.trans τ, ?_⟩
    intro i
    simpa only [Y, Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply] using h (σ.symm i)
  · have hrig := q_collar_rigid hy.1 hq.1 hq.2 (by simpa only [hE, hf] using hsmall)
    have hp := q_equality_forces_weight_pos hy hrig hsep
    have hfy := frame_le_gram (dataQ_ok N10Cert.nonnegQlo N10Cert.nonnegQhi) Y hy.1
    rw [hrig, hf] at hfy
    rw [hj] at hp
    have hh' := (harmonic_endpoint.2.2.2 X hX).1
    rw [energy_two_eq_harmonic] at hh'
    have hh : 45 / 2 ≤ energyE X := hh'
    exfalso
    linarith only [hpay, hfy, hh, mul_pos hL hp]
end Riesz10S3.Middle