import S3N10.Tree
import Mathlib.Tactic.Positivity

/-! A constrained Bernstein sign on a rational subbox, using the original
Lean-for-CAP checker and its soundness for packed subdivision trees. -/

namespace Riesz10S3.C11
open CAP CAP.Bernstein S3N10 N14.Box
noncomputable section

def run (P : Params) : Run :=
  { n := P.n, V := P.V, aH := 0, A := P.A, PpM := 0, W := 0, t1 := [], t2 := [],
    t3 := [], sg := 0, aG := 0, AG := P.A, cuts := [], polys := [], mb := 40, ob := 4, fuel := 64 }

def AtNode (P : Params) (X Y : Nat) (path : List (Nat × Nat)) : Prop :=
  GoodT P P.A (walk P path X) (walks P path [Y])

theorem piece (P : Params) (X Y : Nat) (path : List (Nat × Nat)) (code : Nat)
    (fit : TreeFit P P.A 1 40)
    (check : go (run P) P (binomJ P) 64 code (walk P path X)
      (walks P path [Y]) (fun _ => true) = true) : AtNode P X Y path :=
  (go_sound (run P) P 1 fit le_rfl 64 code _ _ _ (by rw [walks_length]; exact le_rfl) check).1

theorem splitNode (P : Params) (X Y : Nat) (fit : TreeFit P P.A 1 40)
    (axis : Nat) (path : List (Nat × Nat))
    (left : AtNode P X Y ((axis,0)::path)) (right : AtNode P X Y ((axis,1)::path)) :
    AtNode P X Y path :=
  split_goodT P P.A 1 40 axis fit le_rfl _ _ left right

def inBox (P : Params) (x y z : ℝ) : Prop :=
  x ∈ Set.Icc (((P.c1:ℝ)-P.o1)/P.q1) (((P.c1:ℝ)+P.w1-P.o1)/P.q1) ∧
  y ∈ Set.Icc (((P.c2:ℝ)-P.o2)/P.q2) (((P.c2:ℝ)+P.w2-P.o2)/P.q2) ∧
  z ∈ Set.Icc (((P.c3:ℝ)-P.o3)/P.q3) (((P.c3:ℝ)+P.w3-P.o3)/P.q3)

theorem constrained_sign (P : Params) (H G X Y : Nat)
    (hroot : rootIs P H X = true) (groot : rootIs P G Y = true)
    (good : GoodT P P.A X [Y]) (x y z : ℝ) (box : inBox P x y z)
    (hg : pEval P G x y z ≤ 0) : 0 ≤ pEval P H x y z := by
  change (rootOk P H && Nat.beq (rootX P H) X) = true at hroot
  change (rootOk P G && Nat.beq (rootX P G) Y) = true at groot
  simp only [Bool.and_eq_true] at hroot groot
  obtain ⟨_,hq1,hq2,hq3,_⟩ := rootOk_eq P H hroot.1
  obtain ⟨t₁,ht₁,ht₁',e₁⟩ := exists_t _ _ _ _ hq1 x box.1.1 box.1.2
  obtain ⟨t₂,ht₂,ht₂',e₂⟩ := exists_t _ _ _ _ hq2 y box.2.1.1 box.2.1.2
  obtain ⟨t₃,ht₃,ht₃',e₃⟩ := exists_t _ _ _ _ hq3 z box.2.2.1 box.2.2.2
  obtain ⟨f,hf,Ef⟩ := rootX_val P H hroot.1
  obtain ⟨g,hgarr,Eg⟩ := rootX_val P G groot.1
  rw [Nat.eq_of_beq_eq_true hroot.2] at hf
  rw [Nat.eq_of_beq_eq_true groot.2] at hgarr
  let v := fun i : Nat => if i=0 then t₁ else if i=1 then t₂ else t₃
  let u := fun i => 1 - v i
  have hv : ∀ i, 0 ≤ v i := by intro i; dsimp [v]; split_ifs <;> assumption
  have hu : ∀ i, 0 ≤ u i := by intro i; dsimp [u,v]; split_ifs <;> linarith
  have J : Jv P.n u v = 1 := by simp [Jv,u]
  have hpos : 0 < (P.q1 : ℝ)^P.n * (P.q2 : ℝ)^P.n * (P.q3 : ℝ)^P.n := by
    have h₁ : (0:ℝ)<P.q1 := by exact_mod_cast hq1
    have h₂ : (0:ℝ)<P.q2 := by exact_mod_cast hq2
    have h₃ : (0:ℝ)<P.q3 := by exact_mod_cast hq3
    positivity
  have cond : ∀ b ∈ [g], Phi (P.n+1) (hwω P.n u v) b ≤ (P.A:ℝ)*Jv P.n u v := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    rw [J, mul_one]
    exact (Eg x y z t₁ t₂ t₃ e₁ e₂ e₃).trans_le (by linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hg])
  have res := good f [g] hf (List.Forall₂.cons hgarr List.Forall₂.nil) u v hu hv cond
  rw [J, mul_one] at res
  have ef : Phi (P.n+1) (hwω P.n u v) f =
      (P.A:ℝ) + (P.q1:ℝ)^P.n*(P.q2:ℝ)^P.n*(P.q3:ℝ)^P.n*pEval P H x y z :=
    Ef x y z t₁ t₂ t₃ e₁ e₂ e₃
  exact (mul_nonneg_iff_of_pos_left hpos).1 (by linarith)

end
end Riesz10S3.C11
