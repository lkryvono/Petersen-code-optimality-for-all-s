import RieszProof.MatchingCert
import CAP.Wsos.Legendre
import Mathlib.Algebra.BigOperators.Field

/-! The factors of eight and two in the Section 8 edge-price allocation. -/

namespace Riesz10S3.MatchingCert
open Finset
open N10Cert.EP2P2P2P2P2 (lab)
noncomputable section

abbrev Edge := Fin 10 × Fin 10
abbrev Triple := Fin 10 × Fin 10 × Fin 10

def orderedEdges : Finset Edge := univ.filter fun e => e.1 < e.2

def markedTriples : Finset Triple := univ.filter fun t =>
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ lab.ptc t.1 t.2.1 t.2.2 = 0

def incident (t : Triple) (e : Edge) : Bool :=
  e == (t.1, t.2.1) || e == (t.1, t.2.2) || e == (t.2.1, t.2.2)

def multiplicity (e : Edge) : ℕ := if lab.tyc e.1 e.2 = 0 then 8 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem incidence_card : ∀ e : Edge, e.1 < e.2 →
    (markedTriples.filter (fun t => incident t e)).card = multiplicity e := by decide +kernel

set_option maxRecDepth 100000 in
theorem marked_card : markedTriples.card = 40 := by decide +kernel

theorem edge_price_sum (price : Edge → ℝ) :
    (∑ t ∈ markedTriples, ∑ e ∈ orderedEdges.filter (fun e => incident t e),
      price e / multiplicity e) = ∑ e ∈ orderedEdges, price e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    incidence_card e (mem_filter.mp he).2]
  have h : (multiplicity e : ℝ) ≠ 0 := by unfold multiplicity; split <;> norm_num
  field_simp

/-- Sum the forty strict residuals after allocating every edge price. -/
theorem strict_total (base : Triple → ℝ) (price : Edge → ℝ)
    (h : ∀ t ∈ markedTriples, 0 < base t +
      ∑ e ∈ orderedEdges.filter (fun e => incident t e), price e / multiplicity e) :
    0 < (∑ t ∈ markedTriples, base t) + ∑ e ∈ orderedEdges, price e := by
  rw [← edge_price_sum, ← sum_add_distrib]
  exact sum_pos h (card_pos.mp (by rw [marked_card]; decide))

private def form {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (f g : ι → ℝ) :=
  ∑ i, ∑ j, f i * g j * K i j

private def ray {ι : Type*} [DecidableEq ι] (m : ι) (r : ℝ) (i : ι) :=
  if i = m then r else 0

private theorem form_sub_left {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (f g h : ι → ℝ) :
    form K (f-g) h = form K f h - form K g h := by
  simp [form, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem form_sub_right {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (f g h : ι → ℝ) :
    form K f (g-h) = form K f g - form K f h := by
  simp [form, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

private theorem form_ray_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (f : ι → ℝ) (m : ι) (r : ℝ) :
    form K f (ray m r) = r * ∑ i, f i * K i m := by
  simp [form, ray, mul_ite, ite_mul, mul_sum, mul_left_comm, mul_assoc, mul_comm]

private theorem form_ray_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (f : ι → ℝ) (m : ι) (r : ℝ) :
    form K (ray m r) f = r * ∑ i, f i * K m i := by
  unfold form
  rw [sum_comm]
  simp [ray, ite_mul, mul_sum, mul_left_comm, mul_assoc, mul_comm]

/-- Translate the coefficient at the marked neighbour in a positive
semidefinite rooted kernel, retaining the corresponding linear functional. -/
theorem column_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (symm : ∀ i j, K i j = K j i)
    (nonneg : ∀ g : ι → ℝ, 0 ≤ ∑ i, ∑ j, g i * g j * K i j)
    (η a : ℝ) (hη : 0 < η) (f : ι → ℝ) (m : ι) :
    a * (∑ i, f i * K i m) - a^2 / (4*η) * K m m ≤
    η * ∑ i, ∑ j, f i * f j * K i j := by
  let r := a / (2*η)
  have h : 0 ≤ form K (f-ray m r) (f-ray m r) := nonneg _
  rw [form_sub_left, form_sub_right, form_sub_right, form_ray_right, form_ray_left,
    form_ray_right] at h
  simp only [ray, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  simp_rw [symm m] at h
  have ha : η*r + η*r = a := by dsimp [r]; field_simp; ring
  have hc : η*r*r = a^2/(4*η) := by dsimp [r]; field_simp; ring
  change _ ≤ η * form K f f
  rw [← hc, ← ha]
  nlinarith [mul_nonneg hη.le h]

/-- The specific kernel furnished by Lean-for-CAP for tangent triples in ℝ³. -/
theorem legendre_column_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Nat) (hk : k ≤ 8) (a b c f : ι → ℝ) (m : ι) (η slope : ℝ) (hη : 0 < η) :
    let K := fun i j => CAP.Wsos.qV (a i*a j + b i*b j + c i*c j)
      ((a i^2+b i^2+c i^2)*(a j^2+b j^2+c j^2)) k
    slope * (∑ i, f i * K i m) - slope^2/(4*η) * K m m ≤
      η * ∑ i, ∑ j, f i * f j * K i j := by
  dsimp only
  apply column_completion _ (fun i j => by congr 1 <;> ring) _ η slope hη f m
  exact fun g => CAP.Wsos.qV_quad_nonneg k hk g a b c

end
end Riesz10S3.MatchingCert
