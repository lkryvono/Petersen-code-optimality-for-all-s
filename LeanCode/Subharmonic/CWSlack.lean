import Subharmonic.CWThreePoint

/-! Local sums of squares on Gram triples of unit vectors in four dimensions. -/
noncomputable section
namespace Subharmonic.CWThreePoint
open Finset Matrix

/-- Multipliers for the local Gram matrices in the three-point certificates. -/
inductive Weight
  | sos | gram | disk | left | right | gramdisk
  deriving DecidableEq

def Weight.eval : Weight → Price
  | .sos => fun _ _ _ => 1
  | .gram => fun u v t => 1 + 2*u*v*t - u^2-v^2-t^2
  | .disk => fun u _ _ => 1-u^2
  | .left => fun u _ _ => 1+u
  | .right => fun u _ _ => 1-u
  | .gramdisk => fun u v t => (1 + 2*u*v*t - u^2-v^2-t^2)*(1-u^2)

theorem Weight.nonneg (w : Weight) {u v t : ℝ} (h : Physical u v t) :
    0 ≤ w.eval u v t := by
  have hl : 0 ≤ 1+u := by linarith only [h.1.1]
  have hr : 0 ≤ 1-u := by linarith only [h.1.2]
  have hd : 0 ≤ 1-u^2 := by nlinarith only [mul_nonneg hl hr]
  cases w with
  | sos => exact zero_le_one
  | gram => exact h.2.2.2
  | disk => exact hd
  | left => exact hl
  | right => exact hr
  | gramdisk => exact mul_nonneg h.2.2.2 hd

def localBlock {n : ℕ} (w : Weight) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → Price) : Price := fun u v t =>
  w.eval u v t * ∑ i, ∑ j, A i j * p i u v t * p j u v t

theorem localBlock_nonneg {n : ℕ} (w : Weight) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (p : Fin n → Price) {u v t : ℝ} (h : Physical u v t) :
    0 ≤ localBlock w A p u v t := by
  apply mul_nonneg (w.nonneg h)
  have hq := hA.dotProduct_mulVec_nonneg (fun i => p i u v t)
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, mul_sum, mul_left_comm,
    mul_comm, mul_assoc] using hq

def symmetrize (F : Price) : Price := fun u v t =>
  (F u v t + F v u t + F v t u + F t v u + F t u v + F u t v) / 6

theorem Physical.swap12 {u v t : ℝ} (h : Physical u v t) : Physical v u t :=
  ⟨h.2.1,h.1,h.2.2.1, by linarith only [h.2.2.2]⟩

theorem Physical.swap23 {u v t : ℝ} (h : Physical u v t) : Physical u t v :=
  ⟨h.1,h.2.2.1,h.2.1, by linarith only [h.2.2.2]⟩

theorem symmetrize_nonneg {F : Price} (hf : ∀ u v t, Physical u v t → 0 ≤ F u v t)
    {u v t : ℝ} (h : Physical u v t) : 0 ≤ symmetrize F u v t := by
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hf _ _ _ h)
    (hf _ _ _ h.swap12)) (hf _ _ _ h.swap12.swap23)) (hf _ _ _ h.swap12.swap23.swap12))
    (hf _ _ _ h.swap23.swap12)) (hf _ _ _ h.swap23)) (by norm_num)

theorem symmLocalBlock_nonneg {n : ℕ} (w : Weight) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (p : Fin n → Price) {u v t : ℝ} (h : Physical u v t) :
    0 ≤ symmetrize (localBlock w A p) u v t :=
  symmetrize_nonneg (fun _ _ _ => localBlock_nonneg w hA p) h

end Subharmonic.CWThreePoint
