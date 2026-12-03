import RieszProof.ScalarCertBivar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A rational tensor-product Bernstein test for rectangular polynomials.
Rows and columns can have different degrees. Each direction is homogenized
by the affine substitution `(lo+hi*z)/(1+z)`. All nonnegative coefficients
prove positivity on the open right side, and the checker evaluates the
right endpoint separately. -/

namespace Riesz10S3.CellCert.Rect
open MatchingCert

private theorem qsound : Realizes ratArithmetic (fun q : ℚ => (q : ℝ)) where
  rat _ := rfl
  add _ _ := Rat.cast_add _ _
  neg _ := Rat.cast_neg _
  mul _ _ := Rat.cast_mul _ _

def atPoint (A : Arithmetic α) (t : ℚ) : List α → α
  | [] => A.rat 0
  | c :: cs => A.add c (A.mul (A.rat t) (atPoint A t cs))

private theorem atPoint_eval {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f) (t : ℚ) :
    ∀ cs, f (atPoint A t cs) = horner t f cs
  | [] => by simp [atPoint, horner, h.rat]
  | c::cs => by simp [atPoint, horner, h.add, h.mul, h.rat, atPoint_eval h t cs]

def homData (A : Arithmetic α) (lo hi : ℚ) : List α → List α × List ℚ
  | [] => ([], [1])
  | a :: xs =>
    let (p,b) := homData A lo hi xs
    (addCoeffs A (b.map fun q => A.mul (A.rat q) a)
      (addCoeffs A (p.map (A.mul (A.rat lo))) (A.rat 0 :: p.map (A.mul (A.rat hi)))),
     addCoeffs ratArithmetic b (0 :: b))

private theorem horner_map_mul {f : β → ℝ} {g : α → ℝ} (F : α → β) (k z : ℝ)
    (h : ∀ a, f (F a) = k * g a) : ∀ cs, horner z f (cs.map F) = k * horner z g cs
  | [] => by simp [horner]
  | a::as => by simp only [List.map_cons, horner, h, horner_map_mul F k z h as]; ring

private theorem homData_eval {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f)
    (lo hi : ℚ) (t z : ℝ) (hz : (lo : ℝ) + hi*z = (1+z)*t) : ∀ cs : List α,
    horner z f (homData A lo hi cs).1 * (1+z) = (1+z)^cs.length * horner t f cs ∧
    horner z (fun q : ℚ => (q : ℝ)) (homData A lo hi cs).2 = (1+z)^cs.length
  | [] => by simp [homData, horner]
  | a::cs => by
    rcases homData_eval h lo hi t z hz cs with ⟨hp, hb⟩
    have add1 (xs ys : List α) := (h.lift z).add xs ys
    have add2 (xs ys : List ℚ) := (qsound.lift z).add xs ys
    change ∀ (xs ys : List α), horner z f (addCoeffs A xs ys) = _ at add1
    change ∀ (xs ys : List ℚ), horner z (fun q : ℚ => (q : ℝ)) (addCoeffs ratArithmetic xs ys) = _ at add2
    have base := horner_map_mul (fun q : ℚ => A.mul (A.rat q) a) (f a) z
      (f := f) (g := fun q : ℚ => (q : ℝ)) (fun q => by rw [h.mul,h.rat,mul_comm])
    have sc (q : ℚ) := horner_map_mul (A.mul (A.rat q)) (q : ℝ) z
      (f := f) (g := f) (fun v => by rw [h.mul,h.rat])
    simp only [homData, add1, add2, base, sc, horner, h.rat, Rat.cast_zero,
      zero_add, hb, List.length_cons, pow_succ]
    constructor
    · linear_combination ((lo : ℝ) + hi*z)*hp + ((1+z)^cs.length * horner t f cs)*hz
    · ring

private theorem horner_nonneg (z : ℝ) (hz : 0 ≤ z) (f : α → ℝ) :
    ∀ cs, (∀ c ∈ cs, 0 ≤ f c) → 0 ≤ horner z f cs
  | [], _ => by simp [horner]
  | c::cs, h => add_nonneg (h c List.mem_cons_self)
      (mul_nonneg hz (horner_nonneg z hz f cs fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem interval_nonneg {A : Arithmetic α} {f : α → ℝ} (h : Realizes A f)
    (lo hi : ℚ) (cs : List α) (good : ∀ k ∈ (homData A lo hi cs).1, 0 ≤ f k)
    (right : 0 ≤ f (atPoint A hi cs)) {t : ℝ} (hl : lo ≤ t) (hr : t ≤ hi) :
    0 ≤ horner t f cs := by
  rcases hr.eq_or_lt with he | he
  · simpa only [he, atPoint_eval h] using right
  · let z := (t-lo)/(hi-t)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he.le)
    have rel : (lo : ℝ)+hi*z = (1+z)*t := by
      dsimp [z]
      field_simp [ne_of_gt (sub_pos.mpr he)]
      ring
    have eq := (homData_eval h lo hi t z rel cs).1
    have hn := horner_nonneg z hz f _ good
    have hp : 0 < 1+z := by linarith
    exact nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg hn hp.le) (pow_pos hp _)

def checkRow (lo hi : ℚ) (cs : List ℚ) : Bool :=
  (homData ratArithmetic lo hi cs).1.all (fun q => decide (0 ≤ q)) &&
  decide (0 ≤ atPoint ratArithmetic hi cs)

private theorem checkRow_sound {lo hi : ℚ} {cs : List ℚ} (h : checkRow lo hi cs = true)
    {x : ℝ} (hx : lo ≤ x) (hx' : x ≤ hi) : 0 ≤ horner x (fun q : ℚ => (q : ℝ)) cs := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact interval_nonneg qsound lo hi cs (fun q hq => by exact_mod_cast h.1 q hq)
    (by exact_mod_cast h.2) hx hx'

structure Box where
  yl : ℚ
  yh : ℚ
  xl : ℚ
  xh : ℚ

def leaf (P : ScalarBivar.Bi) (b : Box) : Bool :=
  (homData ratArithmetic.lift b.yl b.yh P).1.all (checkRow b.xl b.xh) &&
  checkRow b.xl b.xh (atPoint ratArithmetic.lift b.yh P)

theorem leaf_sound {P : ScalarBivar.Bi} {b : Box} (h : leaf P b = true)
    {y x : ℝ} (hyl : b.yl ≤ y) (hyh : y ≤ b.yh) (hxl : b.xl ≤ x) (hxh : x ≤ b.xh) :
    0 ≤ ScalarBivar.eval P y x := by
  simp only [leaf, Bool.and_eq_true, List.all_eq_true] at h
  exact interval_nonneg (qsound.lift x) _ _ _
    (fun cs hc => checkRow_sound (h.1 cs hc) hxl hxh) (checkRow_sound h.2 hxl hxh) hyl hyh

inductive Tree where
  | leaf
  | y (left right : Tree)
  | x (left right : Tree)

def check (P : ScalarBivar.Bi) (b : Box) : Tree → Bool
  | .leaf => leaf P b
  | .y l r => check P {b with yh := (b.yl+b.yh)/2} l && check P {b with yl := (b.yl+b.yh)/2} r
  | .x l r => check P {b with xh := (b.xl+b.xh)/2} l && check P {b with xl := (b.xl+b.xh)/2} r

theorem check_sound {P : ScalarBivar.Bi} : ∀ (tree : Tree) {b : Box}, check P b tree = true →
    ∀ {y x : ℝ}, b.yl ≤ y → y ≤ b.yh → b.xl ≤ x → x ≤ b.xh → 0 ≤ ScalarBivar.eval P y x
  | .leaf, _, h, _, _, a, b, c, d => leaf_sound h a b c d
  | .y l r, b, h, y, x, a, bb, c, d => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_total y (((b.yl+b.yh)/2 : ℚ) : ℝ) with e | e
    · exact check_sound l h.1 a e c d
    · exact check_sound r h.2 e bb c d
  | .x l r, b, h, y, x, a, bb, c, d => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_total x (((b.xl+b.xh)/2 : ℚ) : ℝ) with e | e
    · exact check_sound l h.1 a bb c e
    · exact check_sound r h.2 a bb e d

end Riesz10S3.CellCert.Rect
