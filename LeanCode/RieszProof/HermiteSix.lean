import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! A sixth-order confluent interpolation remainder with three double real nodes. -/
noncomputable section
namespace Riesz10S3.HermiteSix
open Set

private def Roots (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ z : Fin n → ℝ,
  StrictMono z ∧ ∀ i, z i < 6 ∧ f (z i) = 0

abbrev D (f g : ℝ → ℝ) := ∀ x < 6, HasDerivAt f (g x) x

private theorem between {f g : ℝ → ℝ} (d : D f g) {a b : ℝ} (h : a < b) (hb : b < 6)
    (za : f a = 0) (zb : f b = 0) : ∃ v, a < v ∧ v < b ∧ g v = 0 := by
  obtain ⟨v,hv,hz⟩ := exists_hasDerivAt_eq_zero h
    (fun x hx => (d x (hx.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (za.trans zb.symm) (fun x hx => d x (hx.2.trans hb))
  exact ⟨v,hv.1,hv.2,hz⟩

private theorem drop {n : ℕ} {f g} (d : D f g) (h : Roots (n+1) f) : Roots n g := by
  obtain ⟨z,hz,h0⟩ := h
  have h' (i : Fin n) := between d (hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (h0 i.succ).1
    (h0 i.castSucc).2 (h0 i.succ).2
  choose v hleft hright hval using h'
  refine ⟨v, ?_, fun i => ⟨(hright i).trans (h0 i.succ).1, hval i⟩⟩
  intro i j hij
  exact (hright i).trans_le ((hz.monotone (show i.succ ≤ j.castSucc from hij)).trans (hleft j).le)

private theorem six {g : ℝ → ℝ} {a b c d e f : ℝ} (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (ef : e < f) (hf : f < 6) (za : g a=0) (zb : g b=0) (zc : g c=0)
    (zd : g d=0) (ze : g e=0) (zf : g f=0) : Roots 6 g := by
  refine ⟨![a,b,c,d,e,f], Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> constructor <;> first | assumption | dsimp; linarith

private theorem first_six {f g : ℝ → ℝ} (h : D f g) {a b c x : ℝ}
    (ab : a < b) (bc : b < c) (hc : c < 6) (hx : x < 6)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (za : f a=0) (zb : f b=0) (zc : f c=0) (zx : f x=0)
    (da : g a=0) (db : g b=0) (dc : g c=0) : Roots 6 g := by
  obtain ⟨u,hau,hub,du⟩ := between h ab (bc.trans hc) za zb
  obtain ⟨v,hbv,hvc,dv⟩ := between h bc hc zb zc
  rcases lt_or_gt_of_ne xa with hxa | hax
  · obtain ⟨w,hxw,hwa,dw⟩ := between h hxa (ab.trans (bc.trans hc)) zx za
    exact six hwa hau hub hbv hvc hc dw da du db dv dc
  · rcases lt_or_gt_of_ne xb with hxb | hbx
    · obtain ⟨w,haw,hwx,dw⟩ := between h hax hx za zx
      obtain ⟨y,hxy,hyb,dy⟩ := between h hxb (bc.trans hc) zx zb
      exact six haw (hwx.trans hxy) hyb hbv hvc hc da dw dy db dv dc
    · rcases lt_or_gt_of_ne xc with hxc | hcx
      · obtain ⟨w,hbw,hwx,dw⟩ := between h hbx hx zb zx
        obtain ⟨y,hxy,hyc,dy⟩ := between h hxc hc zx zc
        exact six hau hub hbw (hwx.trans hxy) hyc hc da du db dw dy dc
      · obtain ⟨w,hcw,hwx,dw⟩ := between h hcx hx zc zx
        exact six hau hub hbv hvc hcw (hwx.trans hx) da du db dv dc dw

open Polynomial
private def omegaPoly (a b c : ℝ) : ℝ[X] := (X-C a)^2*(X-C b)^2*(X-C c)^2

private theorem omega_six (a b c : ℝ) :
    (Polynomial.derivative^[6]) (omegaPoly a b c) = C 720 := by
  norm_num [omegaPoly, Function.iterate_succ_apply', derivative_mul, derivative_sub, derivative_pow, C_ofNat]

/-- If the sixth derivative of a residual is positive throughout the domain,
three double zeros force its value to be nonnegative everywhere below 6. -/
theorem nonneg_of_three_contacts (F : Fin 7 → ℝ → ℝ) (d : ∀ i : Fin 6, D (F i.castSucc) (F i.succ))
    (hpos : ∀ x < 6, 0 < F 6 x) {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc : c < 6)
    (hf : ∀ u ∈ ({a,b,c} : Set ℝ), F 0 u = 0 ∧ F 1 u = 0) {x : ℝ} (hx : x < 6) :
    0 ≤ F 0 x := by
  by_contra! hneg
  have hxout : x ∉ ({a,b,c} : Set ℝ) := fun h => hneg.ne (hf x h).1
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxout
  let Ω := omegaPoly a b c
  have hΩ : 0 < Ω.eval x := by
    simp only [Ω, omegaPoly, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxout.1))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxout.2.1))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxout.2.2))
  let γ := F 0 x / Ω.eval x
  have hγ : γ < 0 := div_neg_of_neg_of_pos hneg hΩ
  let g (i : Fin 7) (t : ℝ) := F i t - γ*((Polynomial.derivative^[i.val]) Ω).eval t
  have dg (i : Fin 6) : D (g i.castSucc) (g i.succ) := by
    intro t ht
    apply ((d i t ht).sub (((Polynomial.derivative^[i.val]) Ω).hasDerivAt t |>.const_mul γ)).congr_deriv
    simp [g, Function.iterate_succ_apply']
  have cg (u : ℝ) (hu : u ∈ ({a,b,c}:Set ℝ)) : g 0 u = 0 ∧ g 1 u = 0 := by
    have hf' := hf u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with h | h | h <;> subst u <;>
      simp [g, Ω, omegaPoly, hf'.1, hf'.2, derivative_mul, derivative_sub, derivative_pow]
  have gx : g 0 x = 0 := by simp [g, γ, hΩ.ne']
  have h := first_six (dg 0) hab hbc hc hx hxout.1 hxout.2.1 hxout.2.2
    (cg a (by simp)).1 (cg b (by simp)).1 (cg c (by simp)).1 gx
    (cg a (by simp)).2 (cg b (by simp)).2 (cg c (by simp)).2
  obtain ⟨z,_,hz⟩ := drop (dg 5) (drop (dg 4) (drop (dg 3) (drop (dg 2) (drop (dg 1) h))))
  obtain ⟨hy,he⟩ := hz (0 : Fin 1)
  change F 6 (z 0) - γ*((Polynomial.derivative^[6]) Ω).eval (z 0) = 0 at he
  rw [omega_six, eval_C] at he
  linarith only [hpos _ hy, hγ, he]

end Riesz10S3.HermiteSix
