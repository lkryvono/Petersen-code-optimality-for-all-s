import Subharmonic.Basic
import CAP.Wsos.Sphere3
import Mathlib.Analysis.Matrix.Order

/-! Rooted harmonic blocks on ten labelled points of the three-sphere. -/
noncomputable section
namespace Subharmonic.CWThreePoint
open Finset Matrix CAP.Wsos

abbrev Price := ℝ → ℝ → ℝ → ℝ
abbrev Label := Fin 10
def dot (X : Cloud) (i j : Label) : ℝ := inner ℝ (X i) (X j)
def kernel (k : ℕ) (u v t : ℝ) : ℝ := qV (t-u*v) ((1-u^2)*(1-v^2)) k / k.factorial

/-- The root label itself is omitted. The two other labels may coincide. -/
def RootPSD (F : Price) : Prop := ∀ (X : Cloud), UnitCloud X → ∀ r : Label,
  0 ≤ ∑ i, ∑ j, if r ≠ i ∧ r ≠ j then F (dot X r i) (dot X r j) (dot X i j) else 0

def block {m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ → ℝ) : Price :=
  fun u v t => kernel k u v t * ∑ a, ∑ b, A a b * p a u * p b v

private theorem kernel_psd {X : Cloud} (hu : UnitCloud X) (r : Label) (k : ℕ) (hk : k ≤ 8) :
    (Matrix.of fun i j => kernel k (dot X r i) (dot X r j) (dot X i j)).PosSemidef := by
  obtain ⟨a,b,c,h⟩ := frame_coords4 (X r) (hu r)
  have hA (i j : Label) : dot X i j - dot X r i * dot X r j =
      a (X i)*a (X j)+b (X i)*b (X j)+c (X i)*c (X j) := by
    unfold dot
    linear_combination h (X i) (X j)
  have hW (i : Label) : 1 - (dot X r i)^2 = a (X i)^2+b (X i)^2+c (X i)^2 := by
    simpa only [show dot X i i = 1 by simp [dot,hu i], ← sq] using hA i i
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply, star_trivial, kernel, show dot X j i = dot X i j from real_inner_comm _ _,
      mul_comm (dot X r j) (dot X r i), mul_comm (1-dot X r j^2) (1-dot X r i^2)]
  · intro α
    have hp := qV_quad_nonneg k hk α (fun i => a (X i)) (fun i => b (X i)) (fun i => c (X i))
    have hfactor := div_nonneg hp (Nat.cast_nonneg k.factorial : 0 ≤ (k.factorial:ℝ))
    convert hfactor using 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, mul_sum,
      kernel, hA, hW, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A positive semidefinite coefficient matrix gives an admissible rooted
block for arbitrary real features. The CAP kernel supplies harmonic degrees 0–8. -/
theorem block_psd {m k : ℕ} (hk : k ≤ 8) (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosSemidef)
    (p : Fin m → ℝ → ℝ) : RootPSD (block k A p) := by
  intro X hu r
  let U : Matrix (Fin m) Label ℝ := fun a i => p a (dot X r i)
  let α : Label → ℝ := fun i => if r ≠ i then 1 else 0
  have key := ((kernel_psd hu r k hk).hadamard (hA.conjTranspose_mul_mul_same U)).dotProduct_mulVec_nonneg α
  have hentry (i j : Label) : (Uᴴ*A*U) i j = ∑ a, ∑ b, A a b * p a (dot X r i) * p b (dot X r j) := by
    change (∑ b, (∑ a, star (p a (dot X r i)) * A a b) * p b (dot X r j)) = _
    simp only [star_trivial, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine key.trans_eq ?_
  change (∑ i, star (α i) * ∑ j, (kernel k (dot X r i) (dot X r j) (dot X i j) *
    ((Uᴴ * A * U) i j)) * α j) = _
  simp only [star_trivial, hentry, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases hi : r = i <;> by_cases hj : r = j <;> simp [block, α, hi, hj, mul_sum]

theorem RootPSD.sum {ι : Type*} (s : Finset ι) (F : ι → Price) (h : ∀ a ∈ s, RootPSD (F a)) :
    RootPSD (fun u v t => ∑ a ∈ s, F a u v t) := by
  classical
  intro X hu r
  have H := Finset.sum_nonneg (s := s) (fun a ha => h a ha X hu r)
  rw [sum_comm] at H
  refine H.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp_all

end Subharmonic.CWThreePoint
