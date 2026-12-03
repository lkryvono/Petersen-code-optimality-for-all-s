import RieszProof.MatchingCertApplication
import RieszProof.MatchingCertRetained
import Mathlib.Tactic.FieldSimp

/-! The normalized Legendre polynomial appearing in the matched-triangle
certificate is precisely the scaled tangent-space kernel of Lean-for-CAP. -/

namespace Riesz10S3.MatchingCert
open CAP.Wsos S3N10 Finset
noncomputable section

def legendre (z u v : ℝ) (k : ℕ) : ℝ :=
  qV (v-z*u) ((1-z^2)*(1-u^2)) k / k.factorial

private theorem qV_rec2 (A W : ℝ) (k : Nat) :
    qV A W (k+2) = ((2*(k+1)+1 : Nat) : ℝ)*A*qV A W (k+1) -
      (((k+1)*(k+1) : Nat) : ℝ)*W*qV A W k := rfl

private theorem val_mul (x : Fin 3 → ℝ) (a b : Formula) :
    (a*b).value x = a.value x * b.value x := rfl
private theorem val_sub (x : Fin 3 → ℝ) (a b : Formula) :
    (a-b).value x = a.value x - b.value x := rfl
private theorem val_lit (x : Fin 3 → ℝ) (q : ℚ) : (Formula.lit q).value x = q := rfl
private theorem val_one (x : Fin 3 → ℝ) : (1 : Formula).value x = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num

private theorem scaled_kernel (x : Fin 3 → ℝ) (z u v : Formula) :
    ∀ k, (k.factorial : ℝ) * (Formula.kernel z u v k).value x =
      qV (v.value x - z.value x*u.value x) ((1-(z.value x)^2)*(1-(u.value x)^2)) k
  | 0 => by simp only [Formula.kernel, val_one, Nat.factorial_zero, Nat.cast_one, one_mul]; rfl
  | 1 => by simp only [Formula.kernel, val_sub, val_mul, Nat.factorial_one, Nat.cast_one, one_mul]; simp [qV,qPair]
  | k+2 => by
    rw [qV_rec2, ← scaled_kernel x z u v k, ← scaled_kernel x z u v (k+1), Formula.kernel]
    simp only [val_sub, val_mul, val_one, val_lit, Nat.factorial_succ, Rat.cast_div, Rat.cast_add,
      Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_succ, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp <;> ring

theorem formula_kernel_eq (x : Fin 3 → ℝ) (z u v : Formula) (k : ℕ) :
    (Formula.kernel z u v k).value x = legendre (z.value x) (u.value x) (v.value x) k := by
  unfold legendre
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr
    ((mul_comm _ _).trans (scaled_kernel x z u v k))

private theorem qV_diagonal (t : ℝ) : ∀ k, qV t (t*t) k = (k.factorial : ℝ) * t^k
  | 0 => by simp [qV,qPair]
  | 1 => by simp [qV,qPair]
  | k+2 => by
    rw [qV_rec2, qV_diagonal t (k+1), qV_diagonal t k]
    simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_succ, Nat.cast_one, pow_succ]
    ring

theorem legendre_diagonal (t : ℝ) (k : ℕ) : legendre t t 1 k = (1-t^2)^k := by
  unfold legendre
  rw [← sq, qV_diagonal]
  field_simp

def rootKernel {ι : Type*} (x : ι → E4) (i : ι) (k : ℕ) (j l : ι) : ℝ :=
  legendre (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) k

theorem rootKernel_nonneg {ι : Type*} [Fintype ι] (x : ι → E4)
    (hx : ∀ j, ‖x j‖ = 1) (i : ι) (k : ℕ) (hk : k ≤ 8) (f : ι → ℝ) :
    0 ≤ ∑ j, ∑ l, f j * f l * rootKernel x i k j l := by
  obtain ⟨p,q,r,frame⟩ := frame_coords4 (x i) (hx i)
  have diag : ∀ j, 1 - inner ℝ (x i) (x j)^2 = p (x j)^2 + q (x j)^2 + r (x j)^2 := by
    intro j
    have eq := frame (x j) (x j)
    rw [real_inner_self_eq_norm_sq, hx j, one_pow] at eq
    nlinarith
  have cross : ∀ j l, inner ℝ (x j) (x l) - inner ℝ (x i) (x j)*inner ℝ (x i) (x l) =
      p (x j)*p (x l) + q (x j)*q (x l) + r (x j)*r (x l) := fun j l => by linarith [frame (x j) (x l)]
  simp only [rootKernel, legendre, cross, diag, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  exact mul_nonneg (qV_quad_nonneg k hk f (p ∘ x) (q ∘ x) (r ∘ x)) (by positivity)

/-- Completion for a marked neighbour directly in terms of the sphere's
dot products and the normalization used in the certified numerator. -/
theorem sphere_column_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E4) (hx : ∀ j, ‖x j‖ = 1) (i m : ι) (k : ℕ) (hk : k ≤ 8)
    (f : ι → ℝ) (η a : ℝ) (hη : 0 < η) :
    a * (∑ j, f j * rootKernel x i k j m) -
      a^2/(4*η) * (1-inner ℝ (x i) (x m)^2)^k ≤
      η * ∑ j, ∑ l, f j * f l * rootKernel x i k j l := by
  have symmetry (j l : ι) : rootKernel x i k j l = rootKernel x i k l j := by
    simp only [rootKernel, legendre, real_inner_comm (x j) (x l), mul_comm]
  have result := column_completion (rootKernel x i k) symmetry (rootKernel_nonneg x hx i k hk)
    η a hη f m
  have diagonal : rootKernel x i k m m = (1-inner ℝ (x i) (x m)^2)^k := by
    rw [rootKernel, real_inner_self_eq_norm_sq, hx m, one_pow, legendre_diagonal]
  rwa [diagonal] at result

end
end Riesz10S3.MatchingCert
