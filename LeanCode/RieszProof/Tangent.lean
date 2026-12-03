import RieszProof.TangentTrace

namespace Riesz10S3.Middle
open S3N10 S3N10.CellP Matrix Finset Tangent

private theorem tangent_quad (v : Fin 45 → ℝ) :
    0 ≤ 40*(∑ e, ∑ f, (productEntry e f : ℝ)*v e*v f) +
      450*(∑ e, (near e:ℝ)*v e^2) - 144*(∑ e, v e^2) := by
  have h := gram_positive.posSemidef.dotProduct_mulVec_nonneg v
  have he : star v ⬝ᵥ ((Tangent.gram.map (Int.cast : ℤ → ℝ)) *ᵥ v) =
      ∑ e, ∑ f, (40*((productEntry e f:ℝ)*v e*v f) +
        (if f = e then (450*(near e:ℝ)-144)*v e^2 else 0)) := by
    simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, star_trivial]
    apply sum_congr rfl; intro e he; apply sum_congr rfl; intro f hf
    change v e * (((Tangent.gram e f : ℤ) : ℝ) * v f) = _
    by_cases hef : e=f
    · subst f; simp [Tangent.gram]; ring
    · simp [Tangent.gram,hef,Ne.symm hef]; ring
  rw [he] at h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum] at h
  convert h using 1 <;> try rfl
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]; ring

private theorem near_coord (D : Matrix (Fin 10) (Fin 10) ℝ) :
    pairSum (fun i j => if gP6 i j = 1 then D i j^2 else 0) =
      ∑ e : Fin 45, (near e:ℝ) * coord D e^2 := by
  rw [pair_index]; apply sum_congr rfl; intro e he
  unfold near coord
  split_ifs <;> norm_num

/-- The 45-dimensional certificate for arbitrary symmetric, zero-diagonal Gram perturbations. -/
theorem p_near_tangent (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0) :
    4/25*fro D ≤ pairSum (fun i j => if gP6 i j = 1 then D i j ^ 2 else 0) +
      10*trace (D*dataP.Q*D*dataP.Q) := by
  rw [near_coord, fro_coord D hs hd]
  linarith only [tangent_quad (coord D), scaled_trace D hs hd]

private theorem p_projector_idem : dataP.Q*dataP.Q = dataP.Q := by
  have hi : ∀ i j : Fin 10, ∑ k : Fin 10, numeratorQ i k * numeratorQ k j = 15*numeratorQ i j := by decide +kernel
  ext i j
  have hr : ∑ k : Fin 10, (numeratorQ i k:ℝ)*(numeratorQ k j:ℝ) = 15*(numeratorQ i j:ℝ) := by exact_mod_cast hi i j
  have he : (∑ k : Fin 10, (numeratorQ i k:ℝ)*(numeratorQ k j:ℝ)) = 225*(dataP.Q*dataP.Q) i j := by
    rw [Matrix.mul_apply, mul_sum]
    apply sum_congr rfl; intro k hk; rw [numerator_eq, numerator_eq]; ring
  rw [he, numerator_eq] at hr
  linarith

theorem p_fro_projected (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) :
    fro (dataP.Q*D*dataP.Q) = trace (D*dataP.Q*D*dataP.Q) := by
  let Q := dataP.Q
  change fro (Q*D*Q) = trace (D*Q*D*Q)
  have hq : Qᵀ=Q := q_symmetric
  have hqq : Q*Q=Q := p_projector_idem
  have q2 (B : Matrix (Fin 10) (Fin 10) ℝ) : Q*(Q*B) = Q*B := by rw [← Matrix.mul_assoc,hqq]
  calc
    fro (Q*D*Q) = trace (Q*(D*Q*D*Q)) := by
      rw [fro_eq_trace]; simp only [Matrix.transpose_mul,hq,hs,Matrix.mul_assoc,q2]
    _ = trace ((D*Q*D*Q)*Q) := Matrix.trace_mul_comm _ _
    _ = trace (D*Q*D*Q) := by rw [Matrix.mul_assoc (D*Q*D), hqq]

theorem p_near_tangent_fro (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0) :
    4/25*fro D ≤ pairSum (fun i j => if gP6 i j = 1 then D i j ^ 2 else 0) +
      10*fro (dataP.Q*D*dataP.Q) := by
  rw [p_fro_projected D hs]; exact p_near_tangent D hs hd

#print axioms p_near_tangent_fro
end Riesz10S3.Middle
