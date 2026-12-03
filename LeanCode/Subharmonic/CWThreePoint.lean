import Subharmonic.CWThreePointPSD
import Subharmonic.Mean
import Subharmonic.CohnWoo
import CAP.Schema.ThreePoint.Triples
import S3N10.Typed

/-! Summation of a Cohn–Woo three-point dual inequality over all physical triangles. -/
noncomputable section
namespace Subharmonic.CWThreePoint
open Finset CAP.ThreePoint

def Physical (u v t : ℝ) : Prop := u ∈ Set.Icc (-1) 1 ∧ v ∈ Set.Icc (-1) 1 ∧
  t ∈ Set.Icc (-1) 1 ∧ 0 ≤ 1 + 2*u*v*t-u^2-v^2-t^2

/-- The unordered three-root sum, with the diagonal corrections for ten points. -/
def cyclic (F : Price) (u v t : ℝ) : ℝ :=
  F u v t + F v u t + F v t u + F t v u + F t u v + F u t v +
    (F u u 1 + F v v 1 + F t t 1)/4

private def triangles (X : Cloud) : Price →ₗ[ℝ] ℝ where
  toFun F := sum3 (onT (dot X) F)
  map_add' F G := by
    rw [← sum3_add]
    exact sum3_congr fun i j k => by by_cases he : Distinct3 i j k <;> simp [onT, he]
  map_smul' c F := by
    change sum3 (onT (dot X) (c • F)) = c * sum3 (onT (dot X) F)
    rw [← sum3_smul]
    exact sum3_congr fun i j k => by by_cases he : Distinct3 i j k <;> simp [onT, he]

private def single (f : ℝ → ℝ) : Price := fun u _ _ => f u
private def rooted (F : Price) : Price := single (fun u => F u u 1) + (8:ℝ) • F

private theorem triangles_single (X : Cloud) (f : ℝ → ℝ) :
    triangles X (single f) = 16 * pairSum (fun i j => f (dot X i j)) := by
  have e := sum3_pairs fun i j : Label => f (dot X i j)
  rw [sum_ne_eq_two_mul_sum_lt (fun i j => f (dot X i j))
    (fun i j => congrArg f (real_inner_comm (X j) (X i)))] at e
  change sum3 (fun i j k => if Distinct3 i j k then f (dot X i j) else 0) = _
  rw [e]
  norm_num [pairSum, filter_lt_eq_Ioi, Label]
  ring

private theorem rooted_nonneg {F : Price} (hF : RootPSD F) {X : Cloud} (hu : UnitCloud X) :
    0 ≤ triangles X (rooted F) := by
  let T (i j k : Label) := if i ≠ j ∧ i ≠ k then F (dot X i j) (dot X i k) (dot X j k) else 0
  have hs := sum3_split T
  have hpos : 0 ≤ sum3 T := sum_nonneg fun r _ => hF X hu r
  have hp : (fun i j k => if Distinct3 i j k then T i j k else 0) = onT (dot X) F :=
    funext fun i => funext fun j => funext fun k => by
      by_cases h : Distinct3 i j k
      · simp [onT,T,h, h.1,h.2.1]
      · simp [onT,h]
  rw [hp] at hs
  have hself (i : Label) : dot X i i = 1 := by simp [dot,hu i]
  simp (config := {contextual := true}) [T,hself] at hs
  have hd := sum3_pairs (fun i j : Label => F (dot X i j) (dot X i j) 1)
  norm_num only [Label,Fintype.card_fin,Nat.cast_ofNat,ite_not] at hd
  rw [rooted,map_add,map_smul,smul_eq_mul]
  change 0 ≤ (sum3 fun i j k => if Distinct3 i j k then F (dot X i j) (dot X i j) 1 else 0) +
    8 * sum3 (onT (dot X) F)
  dsimp only [T] at hpos
  linarith only [hs,hd,hpos]

private theorem physical {X : Cloud} (hu : UnitCloud X) (i j k : Label) :
    Physical (dot X i j) (dot X i k) (dot X j k) := by
  have h a b : dot X a b ∈ Set.Icc (-1:ℝ) 1 := by
    simpa [dot, abs_le,hu a, hu b] using abs_real_inner_le_norm (X a) (X b)
  exact ⟨h i j,h i k,h j k, S3N10.gram3_nonneg (hu i) (hu j) (hu k)⟩

/-- The rooted dual lower bound. Each of the 45 edges occurs in eight unordered triangles. -/
theorem pair_bound (f : ℝ → ℝ) (F : Price) (hF : RootPSD F)
    (hres : ∀ u v t, Physical u v t → cyclic F u v t ≤ (f u+f v+f t)/8)
    {X : Cloud} (hu : UnitCloud X) : 0 ≤ pairSum (fun i j => f (dot X i j)) := by
  let R : Price := fun u v t => (f u + f v + f t)/8 - cyclic F u v t
  have hnon : 0 ≤ triangles X R := by
    apply sum3_nonneg (F := onT (dot X) R)
    intro i j k
    by_cases h : Distinct3 i j k <;> simp [onT,h,R,sub_nonneg, hres _ _ _ (physical hu i j k)]
  let Z := R - (3/8:ℝ) • (single f) + (3/4:ℝ) • rooted F
  have he : triangles X Z = 0 := by
    apply sum3_six (dot X) (fun i j => real_inner_comm _ _) Z
    intro u v t
    simp [Z,R,rooted,cyclic,single]
    ring
  simp only [Z,map_add,map_sub,map_smul,smul_eq_mul,triangles_single] at he
  linarith only [he, hnon, rooted_nonneg hF hu]

/-- Relative to Q, centering the pair price by its true shell mean yields the moment gap. -/
theorem moment_bound (k : ℕ) (F : Price) (hp : RootPSD F)
    (hres : ∀ u v t, Physical u v t → cyclic F u v t ≤
      (((1+u)/2)^k + ((1+v)/2)^k + ((1+t)/2)^k - 3*(Ordinary.refMean k : ℝ))/8)
    {X : Cloud} (hu : UnitCloud X) : 0 ≤ delta X (fun z => z^k) := by
  have h := pair_bound (fun u => ((1+u)/2)^k-(Ordinary.refMean k:ℝ)) F hp
    (fun u v t hphys => by linarith only [hres u v t hphys]) hu
  have hd : 0 ≤ zSum X (fun t => t^k) - 45 * (Ordinary.refMean k : ℝ) := by
    simpa only [zSum,z,dot,pairSum,sum_sub_distrib,
      show (∑ i : Fin 10, ∑ _ ∈ Ioi i, (Ordinary.refMean k : ℝ)) = _ from pairSum_constant _] using h
  unfold delta
  linarith only [hd, Ordinary.refMean_eq k]

end Subharmonic.CWThreePoint
