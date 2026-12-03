import RieszProof.Basic
import S3N10.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

noncomputable section
namespace Riesz10S3

open Finset Matrix

def centroidSq (X : Cloud) : ℝ := ‖∑ i, X i‖ ^ 2

private def rows (X : Cloud) : Matrix (Fin 10) (Fin 4) ℝ := of fun i a => (X i).ofLp a

def frameOperator (X : Cloud) : Matrix (Fin 4) (Fin 4) ℝ := (rows X)ᵀ * rows X

/-- The squared Frobenius norm of the centered frame operator. -/
def frameDefect (X : Cloud) : ℝ :=
  let D := frameOperator X - (5 / 2 : ℝ) • 1
  (Dᵀ * D).trace

theorem frameDefect_eq_sum_sq (X : Cloud) : frameDefect X =
    ∑ a, ∑ b, ((frameOperator X - (5 / 2 : ℝ) • 1) b a) ^ 2 := by
  simp only [frameDefect, trace, diag_apply, mul_apply, transpose_apply, sq]

theorem frameDefect_nonneg (X : Cloud) : 0 ≤ frameDefect X := by
  rw [frameDefect_eq_sum_sq]
  positivity

theorem sum_ordered_sym (f : Fin 10 → Fin 10 → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  let g (i j : Fin 10) := if i = j then 0 else f i j
  have hclosed := S3N10.sum_all_eq g (fun i j => by
    by_cases hij : i = j
    · subst j; rfl
    · simp only [g, if_neg hij, if_neg (Ne.symm hij), hs i j])
    (fun i => by simp [g])
  have hp : (∑ i, ∑ j ∈ Ioi i, g i j) = ∑ i, ∑ j ∈ Ioi i, f i j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ hj => if_neg (mem_Ioi.mp hj).ne
  rw [show (∑ i, ∑ j, f i j) =
      (∑ i : Fin 10, ∑ j : Fin 10, if i = j then f i i else 0) + ∑ i, ∑ j, g i j from
    by simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
         by by_cases h : i = j <;> simp [g, h]]
  have hdiag : (∑ i : Fin 10, ∑ j : Fin 10, if i = j then f i i else 0) = ∑ i, f i i := by simp
  simpa only [filter_lt_eq_Ioi, hp, hdiag] using congrArg ((∑ i, f i i) + ·) hclosed

private theorem ordered_sum (f : Fin 10 → Fin 10 → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 1) :
    (∑ i, ∑ j, f i j) = 10 + 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  simpa [hd] using sum_ordered_sym f hs

theorem sum_pair_inner_of_unit {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) :
    (∑ i, ∑ j ∈ Ioi i, inner ℝ (X i) (X j)) = (centroidSq X - 10) / 2 := by
  have h := ordered_sum (fun i j => inner ℝ (X i) (X j)) (fun i j => real_inner_comm _ _)
    (fun i => by simp only [real_inner_self_eq_norm_sq, hX, one_pow])
  have hsum : (∑ i, ∑ j, inner ℝ (X i) (X j)) = centroidSq X := by
    simp only [centroidSq, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [hsum] at h
  linarith

private theorem gram_entry (X : Cloud) (i j : Fin 10) :
    (rows X * (rows X)ᵀ) i j = inner ℝ (X i) (X j) := by
  simp [rows, mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem sum_pair_inner_sq_of_unit {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) :
    (∑ i, ∑ j ∈ Ioi i, (inner ℝ (X i) (X j)) ^ 2) = (frameDefect X + 15) / 2 := by
  let G := rows X * (rows X)ᵀ
  have hGs : ∀ i j, G i j = inner ℝ (X i) (X j) := gram_entry X
  have diag_one (i) : inner ℝ (X i) (X i) = 1 := by simp [hX]
  have htr : (frameOperator X).trace = 10 := by
    rw [frameOperator, trace_mul_comm]
    simp [trace, gram_entry, hX]
  have hsym : (frameOperator X)ᵀ = frameOperator X := by simp [frameOperator]
  have hF : frameDefect X = (frameOperator X * frameOperator X).trace - 25 := by
    norm_num [frameDefect, transpose_sub, transpose_smul, hsym, sub_mul, mul_sub,
      smul_mul, mul_smul, htr, smul_eq_mul]
  have hcyclic : (frameOperator X * frameOperator X).trace = (G * G).trace := by
    unfold frameOperator G
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hGtr : (G * G).trace = ∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2 := by
    simp only [trace, diag_apply, mul_apply, hGs, sq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (inner ℝ (X i) (X j) * ·) (real_inner_comm _ _)
  have h := ordered_sum (fun i j => (inner ℝ (X i) (X j)) ^ 2)
    (fun i j => by rw [real_inner_comm]) (fun i => by rw [diag_one, one_pow])
  linarith

theorem sum_pair_inner {X : Cloud} (hX : IsConfiguration X) :
    (∑ i, ∑ j ∈ Ioi i, inner ℝ (X i) (X j)) = (centroidSq X - 10) / 2 :=
  sum_pair_inner_of_unit hX.1

theorem sum_pair_inner_sq {X : Cloud} (hX : IsConfiguration X) :
    (∑ i, ∑ j ∈ Ioi i, (inner ℝ (X i) (X j)) ^ 2) = (frameDefect X + 15) / 2 :=
  sum_pair_inner_sq_of_unit hX.1

end Riesz10S3
