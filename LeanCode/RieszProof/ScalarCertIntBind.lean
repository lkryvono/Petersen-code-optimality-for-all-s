import RieszProof.ScalarCertBivar
import Mathlib.Tactic

namespace Riesz10S3.ScalarBivar
open MatchingCert

abbrev IntPoly := List (List ℤ)
noncomputable def intEval (a : IntPoly) (y x : ℝ) :=
  horner y (horner x (fun k : ℤ => (k : ℝ))) a

def bindCoeff (d : ℕ) (a : ℤ) (q : ℚ) : Bool :=
  decide (a * (q.den : ℤ) = q.num * (d : ℤ))

def bindRow (d : ℕ) : List ℤ → List ℚ → Bool
  | [], rs => rs.all (fun q => decide (q=0))
  | zs, [] => zs.all (fun k => decide (k=0))
  | z::zs, r::rs => bindCoeff d z r && bindRow d zs rs

def intBind (d : ℕ) : IntPoly → Bi → Bool
  | [], rs => rs.all (bindRow d [])
  | zs, [] => zs.all (fun zs => bindRow d zs [])
  | z::zs,r::rs => bindRow d z r && intBind d zs rs

private theorem coeff_sound {d : ℕ} {a : ℤ} {q : ℚ} (h : bindCoeff d a q = true) :
    (a : ℝ) = (d : ℝ)*q := by
  have e := of_decide_eq_true h
  rw [Rat.cast_def]
  field_simp
  exact_mod_cast e.trans (mul_comm _ _)

private theorem horner_zero (x : ℝ) (f : α → ℝ) :
    ∀ xs : List α, (∀ a ∈ xs, f a = 0) → horner x f xs = 0
  | [],_ => rfl
  | a::as,h => by simp [horner, h a List.mem_cons_self, horner_zero x f as (fun k hk => h k (List.mem_cons_of_mem _ hk))]

private theorem row_sound (d : ℕ) (x : ℝ) : ∀ (a : List ℤ) (r : List ℚ), bindRow d a r = true →
    horner x (fun k : ℤ => (k : ℝ)) a = (d : ℝ) * horner x (fun q : ℚ => (q : ℝ)) r
  | [],rs,h => by
    have he : ∀ q ∈ rs, (q : ℝ) = 0 := fun q hq => by
      have q0 := of_decide_eq_true (List.all_eq_true.mp h q hq)
      simp [q0]
    simp [horner,horner_zero _ _ _ he]
  | z::zs,[],h => by
    have he : ∀ k ∈ z::zs, (k : ℝ) = 0 := fun k hk => by
      have k0 := of_decide_eq_true (List.all_eq_true.mp h k hk)
      simp [k0]
    rw [horner_zero _ _ _ he]
    simp [horner]
  | z::zs,r::rs,h => by
    obtain ⟨hz,ht⟩ := Bool.and_eq_true_iff.mp h
    simp only [horner, coeff_sound hz, row_sound d x zs rs ht]
    ring

theorem intBind_sound (d : ℕ) (y x : ℝ) : ∀ (a : IntPoly) (p : Bi), intBind d a p = true →
    intEval a y x = (d : ℝ)*eval p y x
  | [],ps,h => by
    have he : ∀ r ∈ ps, (d : ℝ)*horner x (fun q : ℚ => (q : ℝ)) r = 0 := fun r hr =>
      (row_sound d x [] r (List.all_eq_true.mp h r hr)).symm
    by_cases hd : d = 0
    · simp [intEval,eval,horner,hd]
    have he' : ∀ r ∈ ps, horner x (fun q : ℚ => (q : ℝ)) r = 0 := fun r hr =>
      (mul_eq_zero.mp (he r hr)).resolve_left (Nat.cast_ne_zero.mpr hd)
    simp [intEval,eval,horner,horner_zero _ _ _ he']
  | z::zs,[],h => by
    have he : ∀ r ∈ z::zs, horner x (fun k : ℤ => (k : ℝ)) r = 0 := fun r hr => by
      simpa [horner] using row_sound d x r [] (List.all_eq_true.mp h r hr)
    unfold intEval eval
    rw [horner_zero _ _ _ he]
    simp [horner]
  | z::zs,p::ps,h => by
    obtain ⟨hz,ht⟩ := Bool.and_eq_true_iff.mp h
    change horner x _ z + y*intEval zs y x = (d : ℝ)*(horner x _ p + y*eval ps y x)
    rw [row_sound d x z p hz, intBind_sound d y x zs ps ht]
    ring

end Riesz10S3.ScalarBivar
