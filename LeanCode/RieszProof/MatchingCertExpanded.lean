import RieszProof.MatchingCertOriginal
import RieszProof.MatchingCertRetained

namespace Riesz10S3.MatchingCert
open Finset S3N10 N10Cert.EP2P2P2P2P2 Formula CAP.ThreePoint
noncomputable section

private theorem cheb_congr {x y : Fin 3 → ℝ} {p q : Formula} (h : p.value x = q.value y) :
    ∀ n, (chebyshev p n).value x = (chebyshev q n).value y
  | 0 => rfl
  | 1 => h
  | n+2 => by
    change (((2:ℚ):ℝ) * p.value x * (chebyshev p (n+1)).value x - (chebyshev p n).value x) =
      (((2:ℚ):ℝ) * q.value y * (chebyshev q (n+1)).value y - (chebyshev q n).value y)
    rw [h, cheb_congr h (n+1), cheb_congr h n]

private theorem folded_congr {α : Type*} (x y : Fin 3 → ℝ) (f g : α → Formula)
    (h : ∀ z, (f z).value x = (g z).value y) :
    ∀ (l : List α) (a b : Formula), a.value x = b.value y →
      ((l.map f).foldl (·+·) a).value x = ((l.map g).foldl (·+·) b).value y
  | [],_,_,eq => eq
  | z::zs,a,b,eq => folded_congr x y f g h zs _ _ (congrArg₂ (·+·) eq (h z))

theorem series_congr {x y : Fin 3 → ℝ} {p q : Formula} (h : p.value x = q.value y)
    (ty start : Nat) (c : List ℤ) : (series ty start p c).value x = (series ty start q c).value y := by
  unfold series
  apply folded_congr
  · rintro ⟨coef,i⟩
    apply congrArg (fun s : ℝ => ((((coef : ℚ)/2^40 : ℚ) : ℝ) * s))
    apply cheb_congr
    change (((2*cert.q0/(cert.iv ty).2:ℚ):ℝ)*p.value x + _) =
      (((2*cert.q0/(cert.iv ty).2:ℚ):ℝ)*q.value y + _)
    rw [h]
    rfl
  · rfl

def columnAt (k i ty : Nat) (t : ℝ) : ℝ := (column k i ty (var 0)).value ![t,0,0]

theorem value_column (k i ty : Nat) (x : Fin 3 → ℝ) (p : Formula) :
    (column k i ty p).value x = columnAt k i ty (p.value x) :=
  series_congr (x:=x) (y:=![p.value x,0,0]) (p:=p) (q:=var 0) rfl _ _ _

def dotProduct (X : Fin 10 → E4) (r j : Fin 10) := inner ℝ (X r) (X j)

def dotEdge (X : Fin 10 → E4) (e : Edge) := dotProduct X e.1 e.2

def coefficientAt (X : Fin 10 → E4) (k i : Nat) (r j : Fin 10) : ℝ :=
  if r=j then 0 else columnAt k i (lab.tyc r j) (dotProduct X r j)

theorem dot_comm (X : Fin 10 → E4) (i j : Fin 10) : dotProduct X i j = dotProduct X j i :=
  real_inner_comm _ _

private theorem cell_types : (∀ r : Fin 10, lab.cl r = 0) ∧
    ∀ r j : Fin 10, lab.tyc r j < 2 := by decide +kernel

theorem rootedForm_expanded (X : Fin 10 → E4) (r j l : Fin 10) :
    HarmonicRetained.rootedForm cert lab X r j l = ∑ k ∈ range 7, ∑ i ∈ range 4,
      coefficientAt X k i r j * coefficientAt X k i r l * rootKernel X r k j l := by
  by_cases hj : r=j
  · subst j; simp [HarmonicRetained.rootedForm,coefficientAt]
  by_cases hl : r=l
  · subst l; simp [HarmonicRetained.rootedForm,coefficientAt]
  rw [HarmonicRetained.rootedForm,if_neg (not_or.mpr ⟨Ne.symm hj,Ne.symm hl⟩),cell_types.1 r]
  have h := root_columns ⟨lab.tyc r j,cell_types.2 r j⟩ ⟨lab.tyc r l,cell_types.2 r l⟩
    (dotProduct X r j) (dotProduct X r l) (dotProduct X j l)
  apply h.trans
  simp only [value_column, Formula.value, Matrix.cons_val_zero, Matrix.cons_val_one,
    coefficientAt,if_neg hj, if_neg hl, rootKernel, dotProduct]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- Interchange two pairs of finite sums, retaining their original ranges. -/
theorem sum_swap_blocks {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (v : α → β → γ → δ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, v a b c d) =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, v a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, v a b c d :=
          sum_congr rfl fun a _ => sum_comm
       _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, v a b c d := sum_comm
       _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, v a b c d :=
          sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm
       _ = _ := sum_congr rfl fun c _ => sum_comm

theorem rooted_sum_expanded (X : Fin 10 → E4) :
    sum3 (HarmonicRetained.rootedForm cert lab X) = ∑ k ∈ range 7, ∑ i ∈ range 4,
      ∑ r, ∑ j, ∑ l, coefficientAt X k i r j * coefficientAt X k i r l * rootKernel X r k j l := by
  unfold sum3
  simp_rw [rootedForm_expanded]
  let w := fun r j l k i => coefficientAt X k i r j * coefficientAt X k i r l * rootKernel X r k j l
  change (∑ r, ∑ j, ∑ l, ∑ k ∈ range 7, ∑ i ∈ range 4, w r j l k i) = _
  simp_rw [sum_swap_blocks univ univ (range 7) (range 4)]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

end
end Riesz10S3.MatchingCert
