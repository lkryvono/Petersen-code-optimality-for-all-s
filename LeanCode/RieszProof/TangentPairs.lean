import RieszProof.TangentCertificate
import S3N10.CellP

namespace Riesz10S3.Middle.Tangent
open Finset S3N10 S3N10.CellP Matrix

private def indexPair (e : Fin 45) := (lo e, hi e)
private theorem injective_pairs : Function.Injective indexPair := by
  have h : ∀ a b : Fin 45, indexPair a = indexPair b → a=b := by decide +kernel
  exact fun _ _ => h _ _

private theorem pairs_image :
    univ.image indexPair = (univ : Finset (Fin 10 × Fin 10)).filter (fun q => q.1<q.2) := by decide +kernel

theorem pair_index (f : Fin 10 → Fin 10 → ℝ) : pairSum f = ∑ e : Fin 45, f (lo e) (hi e) := by
  calc
    pairSum f = ∑ q ∈ (univ : Finset (Fin 10 × Fin 10)).filter (fun p => p.1<p.2), f q.1 q.2 := by
      simp only [pairSum, sum_filter, Fintype.sum_prod_type]
    _ = ∑ e : Fin 45, f (lo e) (hi e) := by rw [←pairs_image, sum_image injective_pairs.injOn]; rfl

private theorem sum_ordered (f : Fin 10 → Fin 10 → ℝ) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + pairSum f + pairSum (fun i j => f j i) := by
  have hswap : pairSum (fun i j => f j i) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    unfold pairSum; simp only [sum_filter]; rw [sum_comm]
  rw [hswap]
  calc
    _ = ∑ i, ∑ j, ((if j = i then f i i else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
      rcases lt_trichotomy i j with h | rfl | h <;> simp [*,ne_of_lt,ne_of_gt,lt_asymm]
    _ = _ := by simp [pairSum, sum_filter, sum_add_distrib]

/-- Fold an arbitrary linear functional on a symmetric zero-diagonal matrix onto 45 entries. -/
theorem fold (D : Matrix (Fin 10) (Fin 10) ℝ) (hs : Dᵀ=D) (hd : ∀ i, D i i=0)
    (f : Fin 10 → Fin 10 → ℝ) :
    (∑ i, ∑ j, D i j * f i j) =
      ∑ e : Fin 45, D (lo e) (hi e) * (f (lo e) (hi e) + f (hi e) (lo e)) := by
  have sy (i j : Fin 10) : D j i = D i j := congrFun (congrFun hs i) j
  rw [sum_ordered, pair_index, pair_index]
  simp only [hd, zero_mul, sum_const_zero, zero_add, mul_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun e _ => congrArg (· * f (hi e) (lo e)) (sy _ _)

end Riesz10S3.Middle.Tangent
