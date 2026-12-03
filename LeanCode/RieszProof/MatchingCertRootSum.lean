import RieszProof.MatchingCertOriginal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Allocate the rooted Legendre squares to the forty marked triangles. -/

namespace Riesz10S3.MatchingCert
open Finset S3N10 N10Cert.EP2P2P2P2P2 Formula
noncomputable section

def partner : Fin 10 → Fin 10 := ![1,0,3,2,5,4,7,6,9,8]

def firstRoot (t : Triple) : Fin 10 := (edgesOf t).1.1
def secondRoot (t : Triple) : Fin 10 := (edgesOf t).1.2
def outsider (t : Triple) : Fin 10 :=
  if lab.tyc t.1 t.2.1 = 0 then t.2.2 else if lab.tyc t.1 t.2.2 = 0 then t.2.1 else t.1

def twoCounts {α β : Type*} [DecidableEq β] (s : Finset α) (left right : α → β) (b : β) : Nat :=
  (s.filter fun t => left t = b).card + (s.filter fun t => right t = b).card

private theorem gather {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (left right : α → β) (f : β → ℝ) :
    ∑ t ∈ s, (f (left t) + f (right t)) = ∑ b, (twoCounts s left right b : ℝ) * f b := by
  have fiber (p : α → β) :
      (∑ t ∈ s, f (p t)) = ∑ b, ((s.filter fun t => p t = b).card : ℝ)*f b := by
    have e := sum_fiberwise_of_maps_to' (s:=s) (t:=univ) (g:=p) (fun i _ => mem_univ _) f
    simpa only [sum_const, nsmul_eq_mul] using e.symm
  rw [sum_add_distrib, fiber, fiber, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [twoCounts, Nat.cast_add, add_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outsider_count : ∀ e : Edge, twoCounts markedTriples
    (fun t => (firstRoot t,outsider t)) (fun t => (secondRoot t,outsider t)) e =
    if e.2 ≠ e.1 ∧ e.2 ≠ partner e.1 then 1 else 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem marked_root_count : ∀ i : Fin 10, twoCounts markedTriples firstRoot secondRoot i = 8 := by
  decide +kernel

/-- Each root–outsider incidence appears once. The own-partner diagonal at
each root occurs in eight marked triangles. -/
theorem allocate_roots (F : Fin 10 → Fin 10 → ℝ) (D : Fin 10 → ℝ) :
    (∑ t ∈ markedTriples, ((F (firstRoot t) (outsider t) + F (secondRoot t) (outsider t)) +
      (D (firstRoot t)/8 + D (secondRoot t)/8))) =
    ∑ r, ((∑ j, if j ≠ r ∧ j ≠ partner r then F r j else 0) + D r) := by
  have hOut := gather markedTriples (fun t => (firstRoot t,outsider t))
    (fun t => (secondRoot t,outsider t)) (fun e : Edge => F e.1 e.2)
  simp only [outsider_count,Fintype.sum_prod_type] at hOut
  have out : (∑ t ∈ markedTriples, (F (firstRoot t) (outsider t) + F (secondRoot t) (outsider t))) =
      ∑ r, ∑ j, if j ≠ r ∧ j ≠ partner r then F r j else 0 := by
    rw [hOut]
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> norm_num
  have hDiag := gather markedTriples firstRoot secondRoot (fun r => D r / 8)
  simp only [marked_root_count, Nat.cast_ofNat] at hDiag
  have diag : (∑ t ∈ markedTriples, (D (firstRoot t)/8 + D (secondRoot t)/8)) = ∑ r, D r := by
    rw [hDiag]
    exact sum_congr rfl fun i _ => by ring
  calc _ = _ + _ := sum_add_distrib
       _ = _ := (congrArg₂ (·+·) out diag).trans sum_add_distrib.symm

/-- The entire marked-neighbour lower bound for a single arbitrary column on
a configuration of unit vectors, after allocating its two linear terms and its
two discounted diagonal terms to the actual marked triangles. -/
theorem allocated_column_le (X : Fin 10 → E4) (hX : ∀ i, ‖X i‖ = 1)
    (k : Nat) (hk : k ≤ 8) (η a : ℝ) (hη : 0 < η) (B : Fin 10 → Fin 10 → ℝ)
    (Bself : ∀ i, B i i = 0) :
    let Z := fun r => (1-inner ℝ (X r) (X (partner r))^2)^k
    let F := fun r j => a*(B r j*rootKernel X r k j (partner r))
    let D := fun r => a*(B r (partner r)*Z r) - a^2/(4*η)*Z r
    (∑ t ∈ markedTriples, ((F (firstRoot t) (outsider t) + F (secondRoot t) (outsider t)) +
      (D (firstRoot t)/8 + D (secondRoot t)/8))) ≤
    η * ∑ r, ∑ j, ∑ l, B r j * B r l * rootKernel X r k j l := by
  intro Z F D
  rw [allocate_roots, mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hK : rootKernel X r k (partner r) (partner r) = Z r := by
    rw [rootKernel, real_inner_self_eq_norm_sq, hX, one_pow, legendre_diagonal]
  have e : ∀ j, B r j*rootKernel X r k j (partner r) =
      (if j = partner r then B r (partner r)*Z r else 0) +
      (if j ≠ r ∧ j ≠ partner r then B r j*rootKernel X r k j (partner r) else 0) := by
    intro j
    by_cases hm : j = partner r
    · simp [hm,hK]
    · by_cases hs : j = r
      · subst j; simp [hm,Bself]
      · simp [hm,hs]
  have split : (∑ j, B r j * rootKernel X r k j (partner r)) = B r (partner r)*Z r +
      ∑ j, if j ≠ r ∧ j ≠ partner r then B r j * rootKernel X r k j (partner r) else 0 := by
    calc _ = ∑ j, _ := sum_congr rfl fun j _ => e j
         _ = _ := by simp [sum_add_distrib]
  have cross : (∑ j, if j ≠ r ∧ j ≠ partner r then F r j else 0) =
      a * ∑ j, if j ≠ r ∧ j ≠ partner r then B r j * rootKernel X r k j (partner r) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [F]
  have h := sphere_column_completion X hX r (partner r) k hk (B r) η a hη
  rw [split] at h
  rw [cross]
  dsimp only [D]
  change _ ≤ η * ∑ j, ∑ l, B r j*B r l*rootKernel X r k j l
  linarith only [h]

end
end Riesz10S3.MatchingCert
