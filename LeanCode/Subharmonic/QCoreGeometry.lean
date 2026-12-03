import Subharmonic.Basic
import Subharmonic.QCoreCert
import RieszProof.MiddleCores
import RieszProof.ReferenceFrames

/-! The harmonic cell and local bound, expressed in normalized Gram coordinates. -/
noncomputable section
namespace Subharmonic.QCore
open S3N10 hiding E4
open Finset Matrix

def refZ (i j : Fin 10) : ℝ := (1 + gQc i j)/2
def cross (i j : Fin 10) : Bool := !(Nat.blt i 5 == Nat.blt j 5)
def err (X : Cloud) (i j : Fin 10) : ℝ := (z X i j - refZ i j)^2
def rsq (X : Cloud) : ℝ := 8 * CellP.pairSum (err X)

/-- These bounds use the prescribed ordering along the pentagrams. -/
inductive Shell : Bool → ℝ → ℝ → Prop
  | deep {z : ℝ} : 0.07 ≤ z → z ≤ 0.11 → Shell false z ((3-Real.sqrt 5)/8)
  | shallow {z : ℝ} : 0.6084 ≤ z → z ≤ 0.75 → Shell false z ((3+Real.sqrt 5)/8)
  | between {z : ℝ} : 0.33 ≤ z → z ≤ 0.75 → Shell true z (1/2)

theorem shell_of_cell {X : Cloud} (hx : UnitCloud X) (hin : InCell 100 ivQ X)
    (hd : DeepIs codeC5C5 X) (hf : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j))
    (hc : Capped X) (i j : Fin 10) (hij : i < j) :
    Shell (cross i j) (z X i j) (refZ i j) := by
  have cap := hc i j hij.ne
  have floor := hf i j hij.ne
  unfold cross refZ gQc
  by_cases same : Nat.blt i 5 = Nat.blt j 5
  · simp only [same, beq_self_eq_true, Bool.not_true, if_true, if_neg (CellQ.c5c5_ne i j hij.ne same)]
    by_cases near : (i.val+10-j.val)%5 = 1 ∨ (i.val+10-j.val)%5 = 4
    · rw [if_pos near, show (1 + -(√5+1)/4)/2 = (3-√5)/8 by ring]
      have le := (hd i j hij.ne).2 ((CellQ.c5c5_adj i j).2 ⟨same, near⟩)
      exact .deep (by unfold z; linarith) (by unfold z; linarith)
    · rw [if_neg near, show (1+(√5-1)/4)/2 = (3+√5)/8 by ring]
      have lo := Riesz10S3.Middle.q_shallow_inner hx hd hij.ne same
        (Bool.eq_false_iff.mpr (fun ha => near ((CellQ.c5c5_adj i j).1 ha).2))
      exact .shallow (by unfold z; linarith) (by linarith)
  · have lo := (hin i j hij.ne).1
    norm_num [ivQ, same] at lo
    simp only [if_neg same, beq_eq_false_iff_ne.mpr same, Bool.not_false]
    norm_num
    exact .between (by unfold z; linarith) (by linarith)

theorem refZ_inner (i j : Fin 10) : refZ i j = z Q (pentaPerm i) (pentaPerm j) := by
  rw [refZ, z, ← dot_Qstar_pentaPerm, ← inner_pt]
  exact congrArg (fun f : Cloud => (1 + inner ℝ (f (pentaPerm i)) (f (pentaPerm j))) / 2)
    (congrArg pt Riesz10S3.coords_Q).symm

theorem sum_refZ (f : ℝ → ℝ) : CellP.pairSum (fun i j => f (refZ i j)) = zSum Q f := by
  simp only [refZ_inner]
  rw [CellP.pairSum_perm (fun i j => f (z Q i j)) (fun i j => by simp only [z, real_inner_comm (Q i) (Q j)])]
  simp only [zSum, Subharmonic.pairSum, CellP.pairSum, filter_lt_eq_Ioi]

theorem rsq_eq {X : Cloud} (hx : UnitCloud X) :
    rsq X = fro (coordM X * (coordM X)ᵀ - dataQ.Gs) := by
  rw [Riesz10S3.Middle.q_gram_sum hx]
  change 8 * CellP.pairSum _ = 2 * CellP.pairSum _
  have eq := CellP.pairSum_congr (F := fun i j => 4*err X i j)
    (G := fun i j => (inner ℝ (X i) (X j) - gQc i j)^2) (fun i j _ => by unfold err z refZ; ring)
  rw [CellP.pairSum_mul_left] at eq
  linarith only [eq]

theorem uniform_harmonic {X : Cloud} (hx : UnitCloud X) (hin : InCell 100 ivQ X)
    (hd : DeepIs codeC5C5 X) : 0.0013 * rsq X ≤ H X := by
  have r := rsq_eq hx
  have h := Riesz10S3.Middle.q_gram_radius hx hin hd
  rw [← r] at h
  unfold H
  by_cases small : rsq X ≤ 1/22500
  · have hg := Riesz10S3.Middle.q_gram_sum hx
    rw [← r] at hg
    have hl := local_Q N10Cert.nonnegQlo N10Cert.nonnegQhi X hx (by linarith only [hg, small])
    have hnon := S3N10.fro_nonneg (coordM X * (coordM X)ᵀ - dataQ.Gs)
    rw [← r] at hnon
    linarith only [hl, hg, hnon]
  · linarith only [h, small]

theorem penalty_eq {X : Cloud} {i j : Fin 10}
    (hs : Shell (cross i j) (z X i j) (refZ i j)) :
    err X i j * penaltyRate (cross i j) (z X i j) (refZ i j) =
      penQ i j (inner ℝ (X i) (X j)) := by
  have hsq := CellQ.sqrt5_sq
  generalize hb : cross i j = b at hs ⊢
  generalize hy : refZ i j = y at hs ⊢
  unfold err
  rw [hy]
  cases hs with
  | deep _ _ =>
    have same : Nat.blt i 5 = Nat.blt j 5 := by simpa [cross] using hb
    simp only [penQ, same, if_true, penaltyRate, Bool.false_eq_true, if_false, z]
    ring_nf
    norm_num [hsq, show (√5 : ℝ)^4 = 25 by rw [show (√5 : ℝ)^4 = ((√5 : ℝ)^2)^2 by ring, hsq]; norm_num]
    ring
  | shallow _ _ =>
    have same : Nat.blt i 5 = Nat.blt j 5 := by simpa [cross] using hb
    simp only [penQ, same, if_true, penaltyRate, Bool.false_eq_true, if_false, z]
    ring_nf
    norm_num [hsq, show (√5 : ℝ)^4 = 25 by rw [show (√5 : ℝ)^4 = ((√5 : ℝ)^2)^2 by ring, hsq]; norm_num]
    ring
  | between _ _ =>
    have diff : Nat.blt i 5 ≠ Nat.blt j 5 := by simpa [cross] using hb
    simp only [penQ, if_neg diff, penaltyRate, if_true, z]
    ring

end Subharmonic.QCore
