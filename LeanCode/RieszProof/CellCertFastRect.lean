import RieszProof.CellCertIntRect
import CAP.UniPos.Packed
import RieszProof.ScalarCertPackedRow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! A Kronecker evaluation in the horizontal coordinate compares one complete
Bernstein row with one packed-integer test. -/

namespace Riesz10S3.CellCert.FastRect
open Polynomial Finset
open scoped Polynomial

structure Axis where
  lo : ℕ
  hi : ℕ
  den : ℕ

noncomputable def Axis.left (a : Axis) : ℝ := (a.lo : ℝ)/a.den
noncomputable def Axis.right (a : Axis) : ℝ := (a.hi : ℝ)/a.den

def add : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::add as bs

def step (a b : ℕ) (cs : List ℕ) : List ℕ := add (cs.map (a*·)) (0::cs.map (b*·))
def timesLin (a b : ℕ) : ℕ → List ℕ → List ℕ
  | 0, cs => cs
  | n+1, cs => step a b (timesLin a b n cs)
def basis (a : Axis) (n k : ℕ) : List ℕ := timesLin a.lo a.hi k (timesLin a.den a.den (n-k) [1])

private theorem len_add : ∀ a b, (add a b).length = max a.length b.length
  | [],_ => by simp [add]
  | _::_,[] => by simp [add]
  | _::as,_::bs => by simp [add,len_add as bs,Nat.succ_max_succ]

private theorem len_step (a b : ℕ) (cs : List ℕ) : (step a b cs).length = cs.length+1 := by
  simp [step,len_add]

private theorem len_timesLin (a b : ℕ) (n : ℕ) (cs : List ℕ) :
    (timesLin a b n cs).length = cs.length+n := by induction n <;> simp_all [timesLin,len_step] <;> omega

private theorem len_basis (a : Axis) {n k : ℕ} (h : k ≤ n) : (basis a n k).length = n+1 := by
  simp only [basis, len_timesLin, List.length_cons, List.length_nil]; omega

def evalList {R : Type*} [Semiring R] (z : R) : List ℕ → R
  | [] => 0
  | c::cs => c + z*evalList z cs

private theorem eval_add {R : Type*} [Semiring R] (z : R) :
    ∀ a b, evalList z (add a b) = evalList z a + evalList z b
  | [],_ => by simp [add, evalList]
  | _::_,[] => by simp [add, evalList]
  | c::cs,d::ds => by simp only [add, evalList, Nat.cast_add, eval_add z cs ds, mul_add]; ac_rfl

private theorem eval_map {R : Type*} [CommSemiring R] (z : R) (v : ℕ) :
    ∀ cs, evalList z (cs.map (v*·)) = v*evalList z cs
  | [] => by simp [evalList]
  | c::cs => by simp only [List.map_cons, evalList, Nat.cast_mul, eval_map z v cs]; ring

private theorem eval_timesLin {R : Type*} [CommSemiring R] (z : R) (a b n : ℕ) (cs : List ℕ) :
    evalList z (timesLin a b n cs) = ((a:R)+b*z)^n * evalList z cs := by
  induction n with
  | zero => simp [timesLin]
  | succ n ih => simp only [timesLin,step,eval_add,evalList,eval_map,ih,Nat.cast_zero,pow_succ]; ring

private theorem eval_basis {R : Type*} [CommSemiring R] (z : R) (a : Axis) (n k : ℕ) :
    evalList z (basis a n k) = ((a.lo:R)+a.hi*z)^k * ((a.den:R)*(1+z))^(n-k) := by
  simp only [basis,eval_timesLin,evalList,Nat.cast_one,mul_zero,add_zero,mul_one,add_mul,mul_one,mul_add]

private theorem evalList_eq_sum {R : Type*} [CommSemiring R] (z : R) :
    ∀ (n : ℕ) (cs : List ℕ), cs.length ≤ n →
      evalList z cs = ∑ i ∈ range n, ((cs[i]?.getD 0 : ℕ) : R)*z^i
  | 0, [], _ => by simp [evalList]
  | 0, _::_, h => by simp at h
  | n+1, [], _ => by simp [evalList]
  | n+1, c::cs, h => by
    rw [sum_range_succ', evalList, evalList_eq_sum z n cs (by simpa using h)]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
      mul_sum,pow_succ]
    rw [add_comm]
    exact congrArg (·+_) (sum_congr rfl fun _ _ => by ring)

noncomputable def axisPoly (a : Axis) (m j : ℕ) : ℕ[X] :=
  (C a.lo + C a.hi*X)^j * (C a.den*(1+X))^(m-j)

private theorem deg_axisPoly (a : Axis) (m j : ℕ) (hj : j ≤ m) : (axisPoly a m j).natDegree ≤ m := by
  have e1 : (C a.lo + C a.hi*X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le))
  have e2 : (C a.den*(1+X)).natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le (by simp) natDegree_X_le))
  have p1 : ((C a.lo+C a.hi*X)^j).natDegree ≤ j := (natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left j e1)
  have p2 : ((C a.den*(1+X))^(m-j)).natDegree ≤ m-j := (natDegree_pow_le ..).trans
    (by simpa using Nat.mul_le_mul_left (m-j) e2)
  exact (natDegree_mul_le ..).trans ((Nat.add_le_add p1 p2).trans (by omega))

def absPart (positive : Bool) (z : ℤ) : ℕ := if positive then z.toNat else (-z).toNat
def coeff (P : List (List ℤ)) (k j : ℕ) : ℤ := ((P[k]?.getD [])[j]?.getD 0)
noncomputable def xRow (P : List (List ℤ)) (s : Bool) (ax : Axis) (m k : ℕ) : ℕ[X] :=
  ∑ j ∈ range (m+1), C (absPart s (coeff P k j)) * axisPoly ax m j

noncomputable def slice (P : List (List ℤ)) (s : Bool) (ay ax : Axis) (n m i : ℕ) : ℕ[X] :=
  ∑ k ∈ range (n+1), C ((basis ay n k)[i]?.getD 0) * xRow P s ax m k

private theorem deg_slice (P : List (List ℤ)) (s : Bool) (ay ax : Axis) (n m i : ℕ) :
    (slice P s ay ax n m i).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_C_mul_le ..).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le ..).trans (deg_axisPoly ax m j (by simpa using hj))

def axValues (ax : Axis) (m z : ℕ) : List ℕ :=
  (List.range (m+1)).map fun j => (ax.lo+ax.hi*z)^j*(ax.den*(1+z))^(m-j)

def xValues (P : List (List ℤ)) (s : Bool) (ax : Axis) (n m z : ℕ) : List ℕ :=
  let vals := axValues ax m z
  (List.range (n+1)).map fun k => ∑ j ∈ range (m+1), absPart s (coeff P k j) * vals[j]?.getD 0

def yValues (ay : Axis) (n : ℕ) : List (List ℕ) := (List.range (n+1)).map (basis ay n)

def rowValue (ys : List (List ℕ)) (xs : List ℕ) (n i : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), ((ys[k]?.getD [])[i]?.getD 0) * xs[k]?.getD 0

private theorem rowValue_eq (P : List (List ℤ)) (s : Bool) (ay ax : Axis) (n m z i : ℕ) :
    rowValue (yValues ay n) (xValues P s ax n m z) n i = (slice P s ay ax n m i).eval z := by
  simp only [rowValue,slice,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro k hk
  have hk' : k < n+1 := mem_range.mp hk
  simp only [yValues,xValues,List.getElem?_map,List.getElem?_range hk',Option.map_some,Option.getD_some]
  congr 1
  simp only [xRow, eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro j hj
  simp [axValues, List.getElem?_range (mem_range.mp hj),axisPoly,eval_add,eval_mul,eval_pow]

private theorem cast_apply (v : ℕ) : (Nat.castRingHom ℝ) v = (v : ℝ) := rfl

private theorem axis_eval (a : Axis) {m j : ℕ} (hj : j ≤ m) (z t : ℝ)
    (h : (a.lo : ℝ)+a.hi*z = a.den*(1+z)*t) :
    (axisPoly a m j).eval₂ (Nat.castRingHom ℝ) z = (a.den*(1+z))^m * t^j := by
  simp only [axisPoly, eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_one,
    cast_apply, h]
  rw [mul_pow (a.den*(1+z)) t]
  rw [show (a.den*(1+z))^j*t^j*(a.den*(1+z))^(m-j) =
      ((a.den*(1+z))^j*(a.den*(1+z))^(m-j))*t^j by ring, ← pow_add, Nat.add_sub_of_le hj]

noncomputable def partValue (P : List (List ℤ)) (s : Bool) (n m : ℕ) (y x : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (∑ j ∈ range (m+1), (absPart s (coeff P k j) : ℝ)*x^j) * y^k

private theorem slice_sum (P : List (List ℤ)) (s : Bool) (ay ax : Axis) (n m : ℕ) (y x v u : ℝ)
    (hy : (ay.lo : ℝ)+ay.hi*v = ay.den*(1+v)*y) (hx : (ax.lo : ℝ)+ax.hi*u = ax.den*(1+u)*x) :
    ∑ i ∈ range (n+1), (slice P s ay ax n m i).eval₂ (Nat.castRingHom ℝ) u * v^i =
      ((ay.den:ℝ)*(1+v))^n * ((ax.den:ℝ)*(1+u))^m * partValue P s n m y x := by
  have xp (k : ℕ) : (xRow P s ax m k).eval₂ (Nat.castRingHom ℝ) u =
      ((ax.den:ℝ)*(1+u))^m * ∑ j ∈ range (m+1), (absPart s (coeff P k j) : ℝ) * x^j := by
    simp only [xRow, eval₂_finsetSum, eval₂_mul, eval₂_C, cast_apply, mul_sum]
    exact sum_congr rfl fun j hj => by rw [axis_eval ax (by simpa using hj) u x hx]; ring
  have yp (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range (n+1), (((basis ay n k)[i]?.getD 0 : ℕ) : ℝ)*v^i =
        ((ay.den:ℝ)*(1+v))^n * y^k := by
    rw [← evalList_eq_sum v (n+1) _ (le_of_eq (len_basis ay hk)), eval_basis, hy, mul_pow]
    rw [show (ay.den*(1+v))^k*y^k*(ay.den*(1+v))^(n-k) =
      ((ay.den*(1+v))^k*(ay.den*(1+v))^(n-k))*y^k by ring, ← pow_add, Nat.add_sub_of_le hk]
  simp only [slice, eval₂_finsetSum, eval₂_mul, eval₂_C, cast_apply, sum_mul]
  rw [sum_comm]
  unfold partValue
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have regroup : (∑ i ∈ range (n+1), (((basis ay n k)[i]?.getD 0 : ℕ) : ℝ) *
      (xRow P s ax m k).eval₂ (Nat.castRingHom ℝ) u * v^i) =
      (xRow P s ax m k).eval₂ (Nat.castRingHom ℝ) u *
      ∑ i ∈ range (n+1), (((basis ay n k)[i]?.getD 0 : ℕ) : ℝ)*v^i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [regroup, xp, yp k (by simpa using hk)]
  ring

private theorem ratio (a : Axis) (hd : 0 < a.den) {t : ℝ} (hl : a.left ≤ t) (hr : t < a.right) :
    ∃ z : ℝ, 0 ≤ z ∧ (a.lo : ℝ) + a.hi*z = a.den*(1+z)*t := by
  have hd' : (0:ℝ) < a.den := by exact_mod_cast hd
  have h1 := (div_le_iff₀ hd').mp hl
  have h2 := (lt_div_iff₀ hd').mp hr
  refine ⟨(t*a.den-a.lo)/(a.hi-t*a.den), div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le), ?_⟩
  field_simp [ne_of_gt (sub_pos.mpr h2)]
  ring

private theorem extend_right {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x, a ≤ x → x < b → 0 ≤ f x) (x : ℝ) (hx : a ≤ x) (hx' : x ≤ b) : 0 ≤ f x := by
  have sub : Set.Ico a b ⊆ {x | 0 ≤ f x} := fun t ht => h t ht.1 ht.2
  have hh := closure_minimal sub (isClosed_le continuous_const hf)
  rw [closure_Ico hab.ne] at hh
  exact hh ⟨hx,hx'⟩

private theorem part_le (P : List (List ℤ)) (ay ax : Axis) (n m : ℕ)
    (dy : 0 < ay.den) (dx : 0 < ax.den) (yp : ay.left < ay.right) (xp : ax.left < ax.right)
    (bound : ∀ i, i ≤ n → ∀ u : ℝ, 0 ≤ u →
      (slice P false ay ax n m i).eval₂ (Nat.castRingHom ℝ) u ≤
      (slice P true ay ax n m i).eval₂ (Nat.castRingHom ℝ) u)
    {y x : ℝ} (yl : ay.left ≤ y) (yh : y ≤ ay.right) (xl : ax.left ≤ x) (xh : x ≤ ax.right) :
      partValue P false n m y x ≤ partValue P true n m y x := by
  apply sub_nonneg.mp
  apply extend_right yp (fun y => partValue P true n m y x - partValue P false n m y x)
    (by unfold partValue; fun_prop) _ y yl yh
  intro y hy hy'
  apply extend_right xp (fun x => partValue P true n m y x - partValue P false n m y x)
    (by unfold partValue; fun_prop) _ x xl xh
  intro x hx hx'
  obtain ⟨v, hv, sy⟩ := ratio ay dy hy hy'
  obtain ⟨u, hu, sx⟩ := ratio ax dx hx hx'
  have hle := sum_le_sum (s := range (n+1)) (fun i h =>
    mul_le_mul_of_nonneg_right (bound i (by simpa using h) u hu) (pow_nonneg hv i))
  rw [slice_sum P false ay ax n m y x v u sy sx, slice_sum P true ay ax n m y x v u sy sx] at hle
  exact sub_nonneg.mpr (le_of_mul_le_mul_left hle (by positivity))

def height (P : List (List ℤ)) := P.length
def width (P : List (List ℤ)) := (P.map List.length).foldr max 0

private theorem rowlen {P : List (List ℤ)} {cs : List ℤ} (h : cs ∈ P) : cs.length ≤ width P := by
  induction P with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem horner_get (x : ℝ) (f : α → ℝ) (zero : α) (hz : f zero = 0) :
    ∀ (n : ℕ) (cs : List α), cs.length ≤ n →
      MatchingCert.horner x f cs = ∑ i ∈ range n, f (cs[i]?.getD zero)*x^i
  | 0, [], _ => by simp [MatchingCert.horner]
  | 0, _::_, h => by simp at h
  | n+1, [], _ => by simp [MatchingCert.horner,hz]
  | n+1, c::cs, h => by
    rw [sum_range_succ', MatchingCert.horner, horner_get x f zero hz n cs (by simpa using h)]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
      mul_sum,pow_succ]
    rw [add_comm]
    exact congrArg (·+_) (sum_congr rfl fun _ _ => by ring)

private theorem parts_diff (P : List (List ℤ)) (y x : ℝ) :
    partValue P true (height P) (width P) y x - partValue P false (height P) (width P) y x =
    MatchingCert.horner y (MatchingCert.horner x (fun i : ℤ => (i : ℝ))) P := by
  rw [horner_get y _ [] rfl (height P+1) P (by simp [height])]
  unfold partValue
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [← sub_mul, ← sum_sub_distrib]
  congr 1
  have hlen : (P[k]?.getD []).length ≤ width P+1 := by
    by_cases h : k < P.length
    · simp only [List.getElem?_eq_getElem h, Option.getD_some]
      exact (rowlen (List.getElem_mem h)).trans (Nat.le_succ _)
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  rw [horner_get x _ 0 Int.cast_zero (width P+1) _ hlen]
  apply sum_congr rfl
  intro j hj
  rw [← sub_mul]
  congr 1
  change (absPart true (coeff P k j) : ℝ) - absPart false (coeff P k j) = ((coeff P k j : ℤ) : ℝ)
  cases coeff P k j <;> simp [absPart] <;> norm_num

def rowTest (w m p1 n1 pz nz : ℕ) : Bool :=
  decide (1 ≤ w ∧ p1 < 2^(w-1) ∧ n1 < 2^(w-1)) && CAP.UniPos.geTest w (m+1) pz nz

def packedRows (P : List (List ℤ)) (ay ax : Axis) (n m w : ℕ) : Bool :=
  let ys := yValues ay n
  let p1 := xValues P true ax n m 1
  let n1 := xValues P false ax n m 1
  let pz := xValues P true ax n m (2^w)
  let nz := xValues P false ax n m (2^w)
  (List.range (n+1)).all fun i => rowTest w m
    (rowValue ys p1 n i) (rowValue ys n1 n i) (rowValue ys pz n i) (rowValue ys nz n i)

private theorem packedRows_sound {P : List (List ℤ)} {ay ax : Axis} {n m w : ℕ}
    (h : packedRows P ay ax n m w = true) (i : ℕ) (hi : i ≤ n) (z : ℝ) (hz : 0 ≤ z) :
    (slice P false ay ax n m i).eval₂ (Nat.castRingHom ℝ) z ≤
    (slice P true ay ax n m i).eval₂ (Nat.castRingHom ℝ) z := by
  unfold packedRows at h
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq, rowValue_eq] at hh
  exact ScalarPackedRow.ge_sound w (m+1) _ _ hh.1.1 (Nat.lt_succ_of_le (deg_slice ..))
    (Nat.lt_succ_of_le (deg_slice ..)) hh.1.2.1 hh.1.2.2 hh.2 hz

def natAxis (l h : ℚ) : Axis :=
  let a := IntRect.axis l h
  ⟨a.lo.toNat, a.hi.toNat, a.den⟩

/-- A safe initial width estimate. The row tests check its validity themselves. -/
def estimateWidth (P : List (List ℤ)) (ay ax : Axis) (n m : ℕ) : ℕ :=
  let top := (P.map (fun r => (r.map Int.natAbs).foldl max 0)).foldl max 0
  top.log2 + (n+1).log2 + (m+1).log2 +
    n * ((max (ay.lo+ay.hi) (2*ay.den)).log2+1) +
    m * ((max (ax.lo+ax.hi) (2*ax.den)).log2+1) + 8

def leaf (P : List (List ℤ)) (b : Rect.Box) : Bool :=
  let ay := natAxis b.yl b.yh
  let ax := natAxis b.xl b.xh
  decide (0 < ay.den ∧ 0 < ax.den ∧ b.yl < b.yh ∧ b.xl < b.xh ∧
    (ay.lo:ℚ)/ay.den = b.yl ∧ (ay.hi:ℚ)/ay.den = b.yh ∧
    (ax.lo:ℚ)/ax.den = b.xl ∧ (ax.hi:ℚ)/ax.den = b.xh) &&
  packedRows P ay ax (height P) (width P) (estimateWidth P ay ax (height P) (width P))

theorem leaf_sound {P : List (List ℤ)} {b : Rect.Box} (h : leaf P b = true)
    {y x : ℝ} (hl : b.yl ≤ y) (hr : y ≤ b.yh) (hl' : b.xl ≤ x) (hr' : x ≤ b.xh) :
    0 ≤ MatchingCert.horner y (MatchingCert.horner x (fun z : ℤ => (z : ℝ))) P := by
  let ay := natAxis b.yl b.yh
  let ax := natAxis b.xl b.xh
  change (decide (0 < ay.den ∧ 0 < ax.den ∧ b.yl < b.yh ∧ b.xl < b.xh ∧
    (ay.lo:ℚ)/ay.den = b.yl ∧ (ay.hi:ℚ)/ay.den = b.yh ∧
    (ax.lo:ℚ)/ax.den = b.xl ∧ (ax.hi:ℚ)/ax.den = b.xh) && _) = true at h
  obtain ⟨h, check⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dy,dx,ylt,xlt,ya,yb,xa,xb⟩ := of_decide_eq_true h
  have ya' : ay.left = (b.yl : ℝ) := by
    simpa only [Axis.left, Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) ya
  have yb' : ay.right = (b.yh : ℝ) := by
    simpa only [Axis.right, Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) yb
  have xa' : ax.left = (b.xl : ℝ) := by
    simpa only [Axis.left, Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) xa
  have xb' : ax.right = (b.xh : ℝ) := by
    simpa only [Axis.right, Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) xb
  rw [← parts_diff P y x]
  apply sub_nonneg.mpr
  apply part_le P ay ax _ _ dy dx (by rw [ya',yb']; exact_mod_cast ylt)
    (by rw [xa',xb']; exact_mod_cast xlt) (packedRows_sound check)
  all_goals simp only [ya',yb',xa',xb']; assumption

def check (P : List (List ℤ)) (b : Rect.Box) : Rect.Tree → Bool
  | .leaf => leaf P b
  | .y l r => check P {b with yh := (b.yl+b.yh)/2} l && check P {b with yl := (b.yl+b.yh)/2} r
  | .x l r => check P {b with xh := (b.xl+b.xh)/2} l && check P {b with xl := (b.xl+b.xh)/2} r

theorem check_sound {P : List (List ℤ)} : ∀ (tree : Rect.Tree) {b : Rect.Box}, check P b tree = true →
    ∀ {y x : ℝ}, b.yl ≤ y → y ≤ b.yh → b.xl ≤ x → x ≤ b.xh →
      0 ≤ MatchingCert.horner y (MatchingCert.horner x (fun i : ℤ => (i : ℝ))) P
  | .leaf, _, h, _, _, a,b,c,d => leaf_sound h a b c d
  | .y l r,b,h,y,x,a,bb,c,d => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_total y (((b.yl+b.yh)/2 : ℚ) : ℝ) with e | e
    · exact check_sound l h.1 a e c d
    · exact check_sound r h.2 e bb c d
  | .x l r,b,h,y,x,a,bb,c,d => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_total x (((b.xl+b.xh)/2 : ℚ) : ℝ) with e | e
    · exact check_sound l h.1 a bb c e
    · exact check_sound r h.2 a bb e d

end Riesz10S3.CellCert.FastRect
