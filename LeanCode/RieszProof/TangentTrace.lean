import RieszProof.TangentPairs

namespace Riesz10S3.Middle.Tangent
open Finset S3N10 Matrix

noncomputable def coord (D : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 45) := D (lo e) (hi e)

theorem trace_fold (D Q : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0) (hsQ : Qᵀ = Q) :
    trace (D*Q*D*Q) = 2*∑ e : Fin 45, ∑ f : Fin 45,
      coord D e * coord D f * (Q (lo e) (lo f)*Q (hi e) (hi f) + Q (lo e) (hi f)*Q (hi e) (lo f)) := by
  let T (a b : Fin 10) := ∑ c, ∑ d, D c d * (Q b c * Q d a)
  have hq (i j : Fin 10) : Q j i = Q i j := congrFun (congrFun hsQ i) j
  have hT (a b : Fin 10) : T a b = ∑ f : Fin 45, coord D f *
      (Q b (lo f)*Q (hi f) a + Q b (hi f)*Q (lo f) a) :=
    fold D hs hd (fun c d => Q b c * Q d a)
  have ht0 : trace (D*Q*D*Q) = ∑ a, ∑ b, D a b*T a b := by
    rw [trace4]; simp only [T, mul_sum]
    apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
    apply sum_congr rfl; intro c hc; apply sum_congr rfl; intro d hd'
    ring
  rw [ht0, fold D hs hd T]
  simp only [hT, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro e he; apply sum_congr rfl; intro f hf
  rw [hq (lo e) (hi f), hq (lo e) (lo f), hq (hi e) (hi f), hq (hi e) (lo f)]
  unfold coord; ring

theorem fro_coord (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0) :
    fro D = 2*∑ e : Fin 45, coord D e ^ 2 := by
  have h := fold D hs hd (fun i j => D i j)
  have hsym (i j : Fin 10) : D j i = D i j := congrFun (congrFun hs i) j
  calc fro D = ∑ i, ∑ j, D i j * D i j := by simp [fro, sq]
       _ = _ := by rw [h, mul_sum]; apply sum_congr rfl; intro e he; rw [hsym (lo e) (hi e)]; unfold coord; ring

theorem numerator_eq (i j : Fin 10) : (numeratorQ i j : ℝ) = 15*dataP.Q i j :=
  congrFun (congrFun formP_mat1 i) j

theorem q_symmetric : dataP.Qᵀ = dataP.Q := by
  ext i j
  have h : ∀ i j : Fin 10, ((numeratorQ i j == numeratorQ j i) = true) := by decide +kernel
  have h' := congrArg (Int.cast : ℤ → ℝ) (eq_of_beq (h i j))
  rw [numerator_eq, numerator_eq] at h'
  change dataP.Q j i = dataP.Q i j
  linarith

theorem scaled_trace (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0) :
    225 * trace (D*dataP.Q*D*dataP.Q) =
    2 * ∑ e : Fin 45, ∑ f : Fin 45, (productEntry e f : ℝ)*coord D e*coord D f := by
  rw [trace_fold D dataP.Q hs hd q_symmetric]
  simp only [mul_sum]
  apply sum_congr rfl; intro e he; apply sum_congr rfl; intro f hf
  simp only [productEntry, Int.cast_add, Int.cast_mul, numerator_eq]
  ring

end Riesz10S3.Middle.Tangent
