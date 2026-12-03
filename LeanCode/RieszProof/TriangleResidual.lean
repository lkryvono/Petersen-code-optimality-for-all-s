import RieszProof.TriangleCert

/-! Equation (P1) over a field of characteristic zero. The integer row and its
denominator are shared by (P1) and the positive-definiteness theorem. -/
namespace Riesz10S3.Triangle

variable {K : Type*} [CommRing K] [Algebra ℚ K]

def basisEntry (k i : ℕ) (t : K) : K :=
  let g := (t + algebraMap ℚ K (2/3)) * (t - algebraMap ℚ K (1/6))
  match k, i with
  | 0, 0 => t + algebraMap ℚ K (1/9)
  | 0, 1 => g
  | 0, 2 => t*g
  | 0, 3 => (2*t^2-1)*g
  | 0, 4 => (4*t^3-3*t)*g
  | 1, 0 => 1
  | 1, 1 => t
  | 1, 2 => g
  | 1, 3 => t*g
  | 1, 4 => (2*t^2-1)*g
  | 2, 0 => 1
  | 2, 1 => g
  | 2, 2 => t*g
  | 3, 0 => t-1
  | 3, 1 => g
  | 4, 0 => t-algebraMap ℚ K (11/36)
  | _, _ => 0

def kernel (k : ℕ) (u v w : K) : K :=
  let a := w-u*v
  let b := (1-u^2)*(1-v^2)
  match k with
  | 0 => 1
  | 1 => a
  | 2 => (3*a^2-b)*algebraMap ℚ K (1/2)
  | 3 => (5*a^3-3*a*b)*algebraMap ℚ K (1/2)
  | 4 => (35*a^4-30*a^2*b+3*b^2)*algebraMap ℚ K (1/8)
  | _ => 0

def bilinearNumerator (r : Fin 4) (k : Fin 5) (u v : K) : K :=
  ∑ i, ∑ j, (integerBlock r k i j : K) * basisEntry k i u * basisEntry k j v

def rootedNumerator (r : Fin 4) (u v w : K) : K :=
  ∑ k : Fin 5, ((1-u^2)^k.val * bilinearNumerator r k u u +
    8 * kernel k u v w * bilinearNumerator r k u v)

def potential (r : Fin 4) (t : K) : K :=
  let z := algebraMap ℚ K (6/7) * (1+t)
  z^7 * (z-algebraMap ℚ K (2/7))^(min r.val 2) * (z-1)^(r.val-2)

/-- The cyclic polynomial in equation (P1), with the five matrices in manuscript order. -/
def residual (r : Fin 4) (u v w : K) : K :=
  (potential r u + potential r v + potential r w -
      potential r (algebraMap ℚ K (-2/3)) - 2*potential r (algebraMap ℚ K (1/6)))*algebraMap ℚ K (1/3) -
  (((numerators r)[0]! : K) * ((u+v+w)*algebraMap ℚ K (1/3)+algebraMap ℚ K (1/9)) +
   ((numerators r)[1]! : K) * ((u^2+v^2+w^2)*algebraMap ℚ K (1/3)-algebraMap ℚ K (1/6)) +
   (rootedNumerator r u v w + rootedNumerator r v w u + rootedNumerator r w u v)*algebraMap ℚ K (1/3)) *
    algebraMap ℚ K (denominator r : ℚ)⁻¹

/-- The full closed Gram domain of a physical triangle, including singular triples. -/
def Feasible (u v w : ℝ) : Prop :=
  u ∈ Set.Icc (-1 : ℝ) 1 ∧ v ∈ Set.Icc (-1 : ℝ) 1 ∧ w ∈ Set.Icc (-1 : ℝ) 1 ∧
  0 ≤ 1+2*u*v*w-u^2-v^2-w^2

/-- Cyclic invariance permits choosing any edge as the first coordinate. -/
theorem residual_cyclic (r : Fin 4) (u v w : K) :
    residual r u v w = residual r v w u := by
  unfold residual; ring

section Maps
variable {L : Type*} [CommRing L] [Algebra ℚ L] (φ : K →ₐ[ℚ] L)

private theorem map_num (n : ℕ) [n.AtLeastTwo] :
    φ (ofNat(n) : K) = (ofNat(n) : L) := map_natCast φ n

private theorem map_basisEntry (k i : ℕ) (t : K) :
    φ (basisEntry k i t) = basisEntry k i (φ t) := by
  unfold basisEntry; split <;> simp [map_num]

private theorem map_kernel (k : ℕ) (u v w : K) :
    φ (kernel k u v w) = kernel k (φ u) (φ v) (φ w) := by
  unfold kernel; split <;> simp [map_num]

private theorem map_rooted (r : Fin 4) (u v w : K) :
    φ (rootedNumerator r u v w) = rootedNumerator r (φ u) (φ v) (φ w) := by
  simp [rootedNumerator, bilinearNumerator, map_basisEntry, map_kernel, map_num]

theorem map_residual (r : Fin 4) (u v w : K) :
    φ (residual r u v w) = residual r (φ u) (φ v) (φ w) := by
  simp [residual, potential, map_rooted, map_num]

end Maps

private theorem rational_contacts : ∀ r : Fin 4,
    residual r (-2/3 : ℚ) (-2/3) (1/6) = 0 ∧
    residual r (-2/3 : ℚ) (1/6) (1/6) = 0 ∧
    residual r (1/6 : ℚ) (1/6) (1/6) = 0 := by
  decide +kernel

private theorem real_of_rat_zero (r : Fin 4) (u v w : ℚ) (h : residual r u v w = 0) :
    residual r (u : ℝ) (v : ℝ) (w : ℝ) = 0 :=
  (map_residual (Algebra.ofId ℚ ℝ) r u v w).symm.trans
    ((congrArg (Algebra.ofId ℚ ℝ) h).trans (map_zero _))

/-- All three contact values in Appendix E.3 vanish exactly for every row. -/
theorem contacts (r : Fin 4) :
    residual r (-2/3 : ℝ) (-2/3) (1/6) = 0 ∧
    residual r (-2/3 : ℝ) (1/6) (1/6) = 0 ∧
    residual r (1/6 : ℝ) (1/6) (1/6) = 0 := by
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using (show residual r (((-2/3 : ℚ) : ℝ)) (((-2/3 : ℚ) : ℝ)) (((1/6 : ℚ) : ℝ)) = 0 ∧
    residual r (((-2/3 : ℚ) : ℝ)) (((1/6 : ℚ) : ℝ)) (((1/6 : ℚ) : ℝ)) = 0 ∧
    residual r (((1/6 : ℚ) : ℝ)) (((1/6 : ℚ) : ℝ)) (((1/6 : ℚ) : ℝ)) = 0 from
    ⟨real_of_rat_zero _ _ _ _ (rational_contacts r).1,
     real_of_rat_zero _ _ _ _ (rational_contacts r).2.1,
     real_of_rat_zero _ _ _ _ (rational_contacts r).2.2⟩)

end Riesz10S3.Triangle
