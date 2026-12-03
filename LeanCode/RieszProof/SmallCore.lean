import RieszProof.MiddlePCore
import RieszProof.Geometry
import RieszProof.Tangent

noncomputable section
open Finset S3N10 S3N10.CellP
namespace Riesz10S3.Middle

private theorem near_taylor {d : ℝ} (hd : |d| ≤ 0.026) :
    0.6+0.72*d+0.83*d^2 ≤ pot (1/6+d) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  have hp : 0 < 5/6-d := by linarith
  have hc : (0.83:ℝ) ≤ 0.72/(5/6-d) := (le_div_iff₀ hp).2 (by linarith)
  have he : pot (1/6+d) = 0.6+0.72*d+(0.72/(5/6-d))*d^2 := by
    unfold pot
    field_simp [show 2-2*(1/6+d) ≠ 0 by linarith, hp.ne'] <;> ring_nf
    field_simp [show 5-d*6 ≠ 0 by linarith] <;> ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

private theorem far_taylor {d : ℝ} (hd : |d| ≤ 0.026) :
    0.3+0.18*d+0.106*d^2 ≤ pot (-2/3+d) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  have hp : 0 < 5/3-d := by linarith
  have hc : (0.106:ℝ) ≤ 0.18/(5/3-d) := (le_div_iff₀ hp).2 (by linarith)
  have he : pot (-2/3+d) = 0.3+0.18*d+(0.18/(5/3-d))*d^2 := by
    unfold pot
    field_simp [show 2-2*(-2/3+d) ≠ 0 by linarith, hp.ne'] <;> ring_nf
    field_simp [show 5-d*3 ≠ 0 by linarith] <;> ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

private def shallowSq (R : Fin 10 → Fin 10 → Bool) (d : Fin 10 → Fin 10 → ℝ) (i j : Fin 10) :=
  if R i j then 0 else (d i j)^2

theorem rounded_taylor (t d : Fin 10 → Fin 10 → ℝ) (R : Fin 10 → Fin 10 → Bool)
    (ht : ∀ i j, i < j → t i j = 1/6 - 5/6*ind R i j + d i j)
    (hd : ∀ i j, i < j → |d i j| ≤ 0.026) :
    45*0.6-0.3*pairSum (ind R)+0.72*pairSum d-0.54*pairSum (fun i j => ind R i j*d i j) +
      0.106*pairSum (fun i j => (d i j)^2) + 0.724*pairSum (shallowSq R d) ≤
      pairSum (fun i j => pot (t i j)) := by
  have h (i j : Fin 10) (hij : i < j) :
      0.6-0.3*ind R i j+0.72*d i j-0.54*(ind R i j*d i j)+0.106*(d i j)^2+
        0.724*shallowSq R d i j ≤ pot (t i j) := by
    rw [ht i j hij]
    by_cases he : R i j = true
    · simp only [shallowSq, he, if_true, ind_true he, mul_one, one_mul]
      norm_num
      linarith only [far_taylor (hd i j hij)]
    · simp only [shallowSq, he, Bool.false_eq_true, if_false, ind_false he, mul_zero, zero_mul, sub_zero]
      linarith only [near_taylor (hd i j hij)]
  simpa only [pairSum_add, pairSum_sub, pairSum_const, pairSum_mul_left] using pairSum_le h

/-- The rounded first and second moments convert the linear terms exactly.
The only remaining geometric input is a lower bound for the shallow-pair squares. -/
theorem small_core_of_shallow {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (hs : Separated X)
    (hU : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 0.0004)
    (hK : pairSum (ind (edgeR X)) = 15)
    (hnear : 0.302 * pairSum (fun i j => roundError X i j ^ 2) ≤
      pairSum (shallowSq (edgeR X) (roundError X))) :
    0.058*frameError X + 0.156*(10+2*pairSum (fun i j => inner ℝ (X i) (X j))) ≤
      energyE X-45/2 := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  let d := roundError X
  have ht (i j : Fin 10) (hij : i < j) :
      t i j = 1/6-5/6*ind (edgeR X) i j + d i j := by
    dsimp [t,d,roundError,tst]
    rw [dl_ne hij.ne]
    ring
  obtain ⟨K,hk,ht₁,ht₂,_⟩ := round_moments t d (edgeR X) ht (fun i j hij =>
    (hs i j hij.ne).trans (by norm_num))
  rw [hK] at hk
  have hT := rounded_taylor t d (edgeR X) ht (p_small_distance hU).2
  rw [hK] at hT
  have hdg (i : Fin 10) : t i i = 1 := by simp [t,real_inner_self_eq_norm_sq,hX]
  have sym (i j : Fin 10) : t i j = t j i := real_inner_comm _ _
  have pos : 0 ≤ ∑ i, ∑ j, t i j := by
    have c := real_inner_self_nonneg (x := ∑ i, X i)
    rw [sum_inner] at c
    simpa only [t, inner_sum] using c
  have hd := sum_all_eq_diag t sym
  have hd₂ := sum_all_eq_diag (fun i j => (t i j)^2) (fun i j => congrArg (·^2) (sym i j))
  simp only [hdg, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat] at hd hd₂
  have hcen : 0 ≤ 10+2*pairSum t := by linarith only [pos,hd]
  have hframe := frame_eq_pair_squares hX
  have hf : 0 ≤ frameError X := fro_nonneg _
  have hz : 0 ≤ pairSum (fun i j => (d i j)^2) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change 0.302*pairSum (fun i j => (d i j)^2) ≤ pairSum (shallowSq (edgeR X) d) at hnear
  change frameError X = (∑ i, ∑ j, (t i j)^2)-25 at hframe
  change 0.058*frameError X + 0.156*(10+2*pairSum t) ≤ _
  rw [energyE_eq_pot X hX]
  change _ ≤ pairSum (fun i j => pot (t i j)) - 45/2
  linarith only [hk,ht₁,ht₂,hT,hcen,hframe,hf,hz,hnear,hd₂]

/-- The finite matrix inequality consumed by the small-error argument. -/
def TangentEstimate : Prop := ∀ (δ : Matrix (Fin 10) (Fin 10) ℝ), δ.transpose = δ →
    (∀ i, δ i i = 0) →
    (4/25)*fro δ ≤ pairSum (fun i j => if gP6 i j = 1 then (δ i j)^2 else 0) +
      10 * Matrix.trace (δ * dataP.Q * δ * dataP.Q)

private theorem small_geometry (cert : TangentEstimate) {X : Cloud}
    (hX : ∀ i, ‖X i‖ = 1) (σ : Equiv.Perm (Fin 10))
    (hσ : ∀ i j, edgeR X (σ i) (σ j) = gadj petersenCode i j)
    (hZ : pairSum (fun i j => roundError X i j ^ 2) ≤ 0.000615) :
    0.302*pairSum (fun i j => roundError X i j ^ 2) ≤
      pairSum (shallowSq (edgeR X) (roundError X)) := by
  let Y := X ∘ σ
  let M := coordM Y
  let δ := M*M.transpose-dataP.Gs
  let ζ := LData.zeta dataP M
  have hu (i : Fin 10) : ‖Y i‖ = 1 := hX (σ i)
  have hok := dataP_ok N10Cert.nonnegP
  have hm := coordM_unit Y hu
  have hq := LData.tQQ_le hok M
  have hframe := LData.fro_frame hok M hm
  have hζ : 0 ≤ ζ := LData.zeta_nonneg hok M
  have hζub : ζ ≤ fro δ / 5 := by
    change _ = fro δ - 5*ζ at hframe
    linarith only [hframe, fro_nonneg (M.transpose*M-(5/2:ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))]
  have hf : fro δ = 2*pairSum (fun i j => roundError X i j ^ 2) := by
    have hsym (i j : Fin 10) : ((gP i j : ℚ):ℝ) = ((gP j i : ℚ):ℝ) := by
      rw [gP_eq, gP_eq, gP6_symm i j]
    have hdiag (i : Fin 10) : ((gP i i : ℚ):ℝ) = 1 := by simp [gP]
    exact (fro_gram_sub Y hu _ hsym hdiag).trans (congrArg (2*·) (relabeled_gram_error X σ hσ))
  have hzsq : ζ^2 ≤ (0.00123/25)*fro δ := by
    have he : fro δ ≤ 0.00123 := by linarith only [hf,hZ]
    have hf0 := fro_nonneg δ
    calc ζ^2 ≤ (fro δ/5)^2 := pow_le_pow_left₀ hζ hζub 2
         _ ≤ _ := by nlinarith only [mul_nonneg hf0 (sub_nonneg.mpr he)]
  have hcert := cert δ (LData.delta_symm hok M) (LData.delta_diag hok M hm)
  have hs (i j : Fin 10) : edgeR X i j = edgeR X j i := by
    simp only [edgeR, ne_comm (a:=i) (b:=j), real_inner_comm (X i) (X j)]
  have hnears : pairSum (fun i j => if gP6 i j = 1 then (δ i j)^2 else 0) =
      pairSum (shallowSq (edgeR X) (roundError X)) := by
    have hperm := pairSum_perm (shallowSq (edgeR X) (roundError X)) (fun i j => by
      simp only [shallowSq, roundError, hs i j, tst_symm hs i j, real_inner_comm (X i) (X j)]) σ
    apply Eq.trans _ hperm
    apply pairSum_congr
    intro i j hij
    have hne : (i:ℕ) ≠ j := fun e => hij.ne (Fin.ext e)
    have hne' : σ i ≠ σ j := fun e => hij.ne (σ.injective e)
    have hd : δ i j = inner ℝ (X (σ i)) (X (σ j)) - ((gP i j:ℚ):ℝ) := by
      change (coordM Y * (coordM Y).transpose - dataP.Gs) i j = _
      rw [Matrix.sub_apply, coordM_gram]
      rfl
    rw [hd, gP_off _ _ hij.ne]
    simp only [shallowSq, roundError, tst, dl_ne hne', ind, hσ i j, gP6, if_neg hne]
    by_cases hb : gadj petersenCode i j = true <;> norm_num [hb]
  rw [hnears] at hcert
  change Matrix.trace (δ*dataP.Q*δ*dataP.Q) ≤ ζ^2 at hq
  linarith only [hf,hcert,hq,hzsq,fro_nonneg δ]

/-- In the small Petersen core the fixed comparison holds. -/
theorem p_small_exclusion_of_tangent (cert : TangentEstimate) {X : Cloud}
    (hX : ∀ i, ‖X i‖ = 1) (hs : Separated X)
    (hU : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 0.0004)
    (hH : energyE X - 45/2 < 26/157) :
    0.058*frameError X + 0.156*(10+2*pairSum (fun i j => inner ℝ (X i) (X j))) ≤ energyE X-45/2 := by
  by_contra! hweak
  obtain ⟨hK, _, σ, hσ⟩ := p_small_graph hX hs hU hH hweak
  exact hweak.not_ge (small_core_of_shallow hX hs hU hK
    (small_geometry cert hX σ hσ (p_small_distance hU).1.le))

/-- A8/A10. The small-error branch of the Petersen core, with the finite Gram
certificate discharged. -/
theorem p_small_exclusion {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (hs : Separated X)
    (hU : pairSum (fun i j => qP (inner ℝ (X i) (X j))) ≤ 0.0004)
    (hH : energyE X - 45/2 < 26/157) :
    0.058*frameError X + 0.156*(10+2*pairSum (fun i j => inner ℝ (X i) (X j))) ≤ energyE X-45/2 :=
  p_small_exclusion_of_tangent p_near_tangent hX hs hU hH

#print axioms p_small_exclusion

end Riesz10S3.Middle
