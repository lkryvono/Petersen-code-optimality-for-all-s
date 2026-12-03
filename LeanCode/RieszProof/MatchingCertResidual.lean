import RieszProof.MatchingCertIdentity
import Mathlib.Tactic.FieldSimp

/-! Section 8's rational marked-triple inequality, including the two pole terms. -/

namespace Riesz10S3.MatchingCert
noncomputable section

open Formula (var)

private theorem val_add (x : Fin 3 → ℝ) (a b : Formula) :
    (a + b).value x = a.value x + b.value x := rfl

private theorem val_sub (x : Fin 3 → ℝ) (a b : Formula) :
    (a - b).value x = a.value x - b.value x := by rfl

private theorem val_mul (x : Fin 3 → ℝ) (a b : Formula) :
    (a * b).value x = a.value x * b.value x := rfl

private theorem val_num (x : Fin 3 → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Formula).value x = n := Rat.cast_natCast _

private theorem val_lit (x : Fin 3 → ℝ) (q : ℚ) :
    (Formula.lit q).value x = (q : ℝ) := rfl

private theorem val_var (x : Fin 3 → ℝ) (i : Fin 3) :
    (var i).value x = x i := rfl

def edgeDenominator (t : ℝ) := (1-t) * (23-18*t)

private theorem val_denom (x : Fin 3 → ℝ) (t : Formula) :
    (Formula.denom t).value x = edgeDenominator (t.value x) := by
  simp only [Formula.denom, edgeDenominator, val_sub, val_mul, val_num x 1, val_num x 23, val_num x 18] <;> norm_num

/-- The single-edge q from Section 8. Its polynomial part is evaluated in the
same Chebyshev coordinates as the certificate's numerator. -/
def edgeQ (x : Fin 3 → ℝ) (t : Formula) : ℝ :=
  let w := t.value x
  let g := (w + 2/3) * (w - 1/6)
  (Formula.potential t).value x + ((1-Formula.eta-12*Formula.mu : ℚ) : ℝ) *
    w / (2*(1-w)) - ((5*Formula.mu/12 : ℚ) : ℝ) * (54/5) * g^2 / edgeDenominator w

private theorem edge_clearing (x : Fin 3 → ℝ) (t : Formula) (marked : Bool)
    (h : t.value x < 1) :
    (Formula.edgeNumerator t marked).value x =
    edgeDenominator (t.value x) * (edgeQ x t +
      if marked then (Formula.eta : ℝ)/(2*(1-t.value x)) else 0) := by
  have h₁ : 0 < 1 - t.value x := by linarith
  have h₂ : 0 < 23 - 18 * t.value x := by linarith
  cases marked <;>
    simp only [Formula.edgeNumerator, Bool.false_eq_true, ↓reduceIte, val_add, val_mul,
      val_sub, val_lit, val_num x 0, val_num x 18, val_num x 23, val_denom, edgeQ, edgeDenominator, Rat.cast_div,
      Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one] <;>
    field_simp [ne_of_gt h₁, ne_of_gt h₂] <;> ring_nf <;>
    field_simp [show 23-t.value x*18 ≠ 0 by linarith] <;> ring

/-- Margin and square-completion term plus the three edge prices and the pole
of the marked edge, with the incidence factors 1/8, 1/2 and 1/2. -/
def residual (z u v : ℝ) : ℝ :=
  let x := ![z, u, v]
  (Formula.common (var 0) (var 1) (var 2)).value x +
    (edgeQ x (var 0) + Formula.eta / (2*(1-z)))/8 +
    edgeQ x (var 1)/2 + edgeQ x (var 2)/2

theorem numerator_eq_residual (z u v : ℝ) (hz : z < 1) (hu : u < 1) (hv : v < 1) :
    numerator z u v = residual z u v * (edgeDenominator z * edgeDenominator u * edgeDenominator v) := by
  rw [expanded_eq]
  simp only [Formula.sectionEightNumerator, val_add, val_mul, val_lit, val_denom,
    edge_clearing ![z, u, v] (var 0) true hz, edge_clearing ![z, u, v] (var 1) false hu,
    edge_clearing ![z, u, v] (var 2) false hv, val_var, residual, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

theorem residual_pos (z u v : ℝ)
    (hz : z ∈ Set.Icc (-86 / 100 : ℝ) (-78 / 100))
    (hu : u ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000))
    (hv : v ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000)) : 0 < residual z u v := by
  have below : ∀ t : ℝ, t ≤ 485/1000 → t < 1 := by intro t ht; linarith
  have hz' : z < 1 := by linarith [hz.2]
  have hd : ∀ t : ℝ, t < 1 → 0 < edgeDenominator t := fun t h =>
    mul_pos (by linarith) (by linarith)
  have h := numerator_pos z u v hz hu hv
  rw [numerator_eq_residual z u v hz' (below u hu.2) (below v hv.2)] at h
  exact (mul_pos_iff_of_pos_right (mul_pos (mul_pos (hd z hz') (hd u (below u hu.2)))
    (hd v (below v hv.2)))).mp h

end
end Riesz10S3.MatchingCert
