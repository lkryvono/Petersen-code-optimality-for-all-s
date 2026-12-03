import RieszProof.CellCertRect

/-! A division-free bivariate Bernstein test. All coefficient operations in a
box are additions and products of integers. -/

namespace Riesz10S3.CellCert.IntRect
open MatchingCert

structure Ops (α : Type) where
  zero : α
  add : α → α → α
  smul : Int → α → α

def integers : Ops Int := ⟨0, (· + ·), (· * ·)⟩

def zipAdd (O : Ops α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | a::as, b::bs => O.add a b :: zipAdd O as bs

def rows : Ops (List Int) := ⟨[], zipAdd integers, fun i row => row.map (i * ·)⟩

structure Represents {α : Type} (O : Ops α) (f : α → ℝ) : Prop where
  zero : f O.zero = 0
  add : ∀ a b, f (O.add a b) = f a + f b
  smul : ∀ m a, f (O.smul m a) = (m : ℝ) * f a

private theorem intRep : Represents integers (fun i : Int => (i : ℝ)) :=
  ⟨Int.cast_zero, Int.cast_add, Int.cast_mul⟩

private theorem zip_eval {O : Ops α} {f : α → ℝ} (hf : Represents O f) (t : ℝ) :
    ∀ a b, horner t f (zipAdd O a b) = horner t f a + horner t f b
  | [], _ => by simp [horner, zipAdd]
  | _::_, [] => by simp [horner, zipAdd]
  | a::as,b::bs => by simp only [zipAdd, horner, hf.add, zip_eval hf t as bs]; ring

private theorem mapped {f : α → ℝ} {g : β → ℝ} (F : α → β) (k z : ℝ)
    (h : ∀ a, g (F a) = k * f a) : ∀ cs, horner z g (cs.map F) = k * horner z f cs
  | [] => by simp [horner]
  | a::as => by simp only [List.map_cons, horner, h, mapped F k z h as]; ring

private theorem rowRep (x : ℝ) : Represents rows (horner x (fun i : Int => (i : ℝ))) :=
  ⟨rfl, zip_eval intRep x, fun m => mapped (m * ·) m x (Int.cast_mul m)⟩

def transform (O : Ops α) (l h d : Int) : List α → List α × List Int
  | [] => ([], [1])
  | a :: cs =>
    let (p,b) := transform O l h d cs
    let db := b.map (d * ·)
    (zipAdd O (b.map (fun k => O.smul k a))
      (zipAdd O (p.map (O.smul l)) (O.zero :: p.map (O.smul h))),
     zipAdd integers db (0 :: db))

private theorem transform_eval {O : Ops α} {f : α → ℝ} (hf : Represents O f)
    (l h d : Int) (t z : ℝ) (hz : (l : ℝ)+h*z = d*(1+z)*t) : ∀ cs : List α,
    horner z f (transform O l h d cs).1 * (d*(1+z)) = (d*(1+z))^cs.length * horner t f cs ∧
    horner z (fun i : Int => (i : ℝ)) (transform O l h d cs).2 = (d*(1+z))^cs.length
  | [] => by simp [transform, horner]
  | a::cs => by
    obtain ⟨hp, hb⟩ := transform_eval hf l h d t z hz cs
    have ha := mapped (fun k => O.smul k a) (f a) z
      (g := f) (f := fun i : Int => (i : ℝ)) (fun k => (hf.smul k a).trans (mul_comm _ _))
    have hm (v : Int) := mapped (O.smul v) (v : ℝ) z (f := f) (g := f) (hf.smul v)
    have hd := mapped (d * ·) (d : ℝ) z (f := fun i : Int => (i : ℝ))
      (g := fun i : Int => (i : ℝ)) (Int.cast_mul d)
    simp only [transform, zip_eval hf, zip_eval intRep, ha, hm, hd, hb, horner,
      hf.zero, Int.cast_zero, zero_add, List.length_cons, pow_succ]
    constructor
    · linear_combination ((l : ℝ)+h*z)*hp + ((d*(1+z))^cs.length * horner t f cs)*hz
    · ring

def atEnd (O : Ops α) (h d : Int) : List α → α × Int
  | [] => (O.zero, 1)
  | c :: cs =>
    let (v,den) := atEnd O h d cs
    (O.add (O.smul den c) (O.smul h v), d*den)

private theorem end_eval {O : Ops α} {f : α → ℝ} (hf : Represents O f) (h d : Int)
    (t : ℝ) (ht : (h : ℝ) = d*t) : ∀ cs : List α,
    f (atEnd O h d cs).1 * d = (d : ℝ)^cs.length * horner t f cs ∧
    ((atEnd O h d cs).2 : ℝ) = (d : ℝ)^cs.length
  | [] => by simp [atEnd, hf.zero, horner]
  | a::cs => by
    obtain ⟨hv, hb⟩ := end_eval hf h d t ht cs
    simp only [atEnd, hf.add, hf.smul, Int.cast_mul, hb, List.length_cons, horner, pow_succ]
    exact ⟨by linear_combination (h : ℝ)*hv + ((d : ℝ)^cs.length * horner t f cs)*ht, mul_comm _ _⟩

structure Axis where
  lo : Int
  hi : Int
  den : Nat

def Axis.left (a : Axis) : ℚ := a.lo / (a.den : ℚ)
def Axis.right (a : Axis) : ℚ := a.hi / (a.den : ℚ)

private theorem nonneg_eval (z : ℝ) (hz : 0 ≤ z) (f : α → ℝ) :
    ∀ cs, (∀ c ∈ cs, 0 ≤ f c) → 0 ≤ horner z f cs
  | [], _ => by simp [horner]
  | c::cs, h => add_nonneg (h c List.mem_cons_self)
      (mul_nonneg hz (nonneg_eval z hz f cs fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem axis_sound {O : Ops α} {f : α → ℝ} (hf : Represents O f) (a : Axis)
    (hd : 0 < a.den) (cs : List α) (good : ∀ k ∈ (transform O a.lo a.hi a.den cs).1, 0 ≤ f k)
    (right : 0 ≤ f (atEnd O a.hi a.den cs).1) {t : ℝ}
    (hl : a.left ≤ t) (hr : t ≤ a.right) : 0 ≤ horner t f cs := by
  have dpos : (0 : ℝ) < a.den := by exact_mod_cast hd
  simp only [Axis.left, Axis.right, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hl hr
  rcases hr.eq_or_lt with he | he
  · have relation : (a.hi : ℝ) = (a.den : Int)*t := by rw [he]; push_cast; field_simp
    have key := (end_eval hf a.hi a.den t relation cs).1
    push_cast at key
    exact nonneg_of_mul_nonneg_right (key ▸ mul_nonneg right dpos.le) (pow_pos dpos _)
  · have htop := (lt_div_iff₀ dpos).mp he
    have hbot := (div_le_iff₀ dpos).mp hl
    let z := (t*a.den-a.lo)/(a.hi-t*a.den)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hbot) (sub_nonneg.mpr htop.le)
    have rel : (a.lo : ℝ)+a.hi*z = (a.den : Int)*(1+z)*t := by
      push_cast
      dsimp [z]
      field_simp [ne_of_gt (sub_pos.mpr htop)]
      ring
    have eq := (transform_eval hf a.lo a.hi a.den t z rel cs).1
    push_cast at eq
    have hn := nonneg_eval z hz f _ good
    have hp : 0 < (a.den : ℝ)*(1+z) := mul_pos dpos (by linarith)
    exact nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg hn hp.le) (pow_pos hp _)

def rowCheck (a : Axis) (cs : List Int) : Bool :=
  (transform integers a.lo a.hi a.den cs).1.all (fun c => decide (0 ≤ c)) &&
  decide (0 ≤ (atEnd integers a.hi a.den cs).1)

private theorem row_sound {a : Axis} (hd : 0 < a.den) {cs : List Int}
    (hc : rowCheck a cs = true) {x : ℝ} (hl : a.left ≤ x) (hr : x ≤ a.right) :
    0 ≤ horner x (fun i : Int => (i : ℝ)) cs := by
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact axis_sound intRep a hd cs (fun i hi => by exact_mod_cast hc.1 i hi) (by exact_mod_cast hc.2) hl hr

def leaf (P : List (List Int)) (ay ax : Axis) : Bool :=
  decide (0 < ay.den ∧ 0 < ax.den) &&
  (transform rows ay.lo ay.hi ay.den P).1.all (rowCheck ax) &&
  rowCheck ax (atEnd rows ay.hi ay.den P).1

theorem leaf_sound {P : List (List Int)} {ay ax : Axis} (h : leaf P ay ax = true)
    {y x : ℝ} (hl : ay.left ≤ y) (hr : y ≤ ay.right)
    (hl' : ax.left ≤ x) (hr' : x ≤ ax.right) :
    0 ≤ horner y (horner x (fun i : Int => (i : ℝ))) P := by
  simp only [leaf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact axis_sound (rowRep x) ay h.1.1.1 P
    (fun cs hc => row_sound h.1.1.2 (h.1.2 cs hc) hl' hr') (row_sound h.1.1.2 h.2 hl' hr') hl hr

def axis (lo hi : ℚ) : Axis := ⟨lo.num*hi.den, hi.num*lo.den, lo.den*hi.den⟩

@[simp] theorem axis_left (lo hi : ℚ) : (axis lo hi).left = lo := by
  unfold Axis.left axis
  push_cast
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hi.den_nz), Rat.num_div_den]

@[simp] theorem axis_right (lo hi : ℚ) : (axis lo hi).right = hi := by
  unfold Axis.right axis
  push_cast
  rw [mul_comm (lo.den : ℚ) (hi.den : ℚ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr lo.den_nz),
    Rat.num_div_den]

def check (P : List (List Int)) (b : Rect.Box) : Rect.Tree → Bool
  | .leaf => leaf P (axis b.yl b.yh) (axis b.xl b.xh)
  | .y l r => check P {b with yh := (b.yl+b.yh)/2} l && check P {b with yl := (b.yl+b.yh)/2} r
  | .x l r => check P {b with xh := (b.xl+b.xh)/2} l && check P {b with xl := (b.xl+b.xh)/2} r

theorem check_sound {P : List (List Int)} : ∀ (tree : Rect.Tree) {b : Rect.Box},
    check P b tree = true → ∀ {y x : ℝ}, b.yl ≤ y → y ≤ b.yh → b.xl ≤ x → x ≤ b.xh →
    0 ≤ horner y (horner x (fun i : Int => (i : ℝ))) P
  | .leaf, b, h, y, x, a, bb, c, d =>
    leaf_sound (ay := axis b.yl b.yh) (ax := axis b.xl b.xh) h
      (by simpa only [axis_left] using a) (by simpa only [axis_right] using bb)
      (by simpa only [axis_left] using c) (by simpa only [axis_right] using d)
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

end Riesz10S3.CellCert.IntRect
