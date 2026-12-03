import RieszProof.CellCertIntRect
import RieszProof.CellCertFixedBinding
import RieszProof.ScalarCertIntBind

namespace Riesz10S3.CellCert.WindowPoly

open ScalarBivar
noncomputable section

def t := sub (scale (1/3) X) (C 1)
def denX := mul (sub (C 6) X) (sub (C 41) (scale 6 X))
def contacts := pow (mul (sub X (C 1)) (sub X (C (7/2)))) 2
def base := mul contacts (Rlo 40)
def eps : ℚ := 1 / 10^14
def delta := sub (pow X 7) (C ((15+30*(7/2)^7)/45))
def hden := mul (sub (scale (1/2) X) (C (3/2))) (sub (C 41) (scale 6 X))
def c1 := add (scale 2 t) (C (2/9))
def f2 := sub (scale 2 (pow t 2)) (C (1/3))
def cubic := add (sub (scale 2 (pow t 3)) t) (C (1/9))

def cheb (v : Bi) (a b : Bi) : List Int → Bi
  | [] => C 0
  | k::ks => add (scale (k : ℚ) a) (cheb v b (sub (scale 2 (mul v b)) a) ks)

def columnRow (w : Window) : FixedRow := ⟨w.fraction, 0, 0, 0, 0, 0, 0, 0, 0, w.columns⟩

def coefficients (c : Cell) (w : Window) (tau : Nat) : List Int :=
  (List.range 11).map (combined c.cert (columnRow w) tau)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_window_columns_bound :
    windowCells.all (fun c => (windows c).all (fun w => (List.range c.cert.nt).all
      (fun tau => w.columns.all (fun col => decide ((column c.cert col tau).length ≤ 11))))) = true := by
  decide +kernel

def atom (c : Cell) (w : Window) (tau : Nat) : Bi :=
  let iv := edgeInterval c.cert tau
  let ξ := scale (1/(iv.2-iv.1)) (sub (scale 2 t) (C (iv.1+iv.2)))
  let cols := scale (1/(10^7*2^40)) (cheb ξ (C 1) ξ (coefficients c w tau))
  let lower := ((w.lower[tau]?.getD 0 : Int) : ℚ) / 10^10
  let mu (i : Nat) : ℚ := ((w.moments[i]?.getD 0 : Nat) : ℚ)/10^7
  let boost := sub (add (scale 12 hden) (scale (1/6) contacts)) (mul c1 denX)
  sub (add (add (scale (1-w.fraction) hden) (scale ((w.seventh : ℚ)/10^12) (mul delta denX)))
        (mul (sub cols (C lower)) denX))
    (add (add (scale (mu 0) (mul c1 denX)) (scale (mu 1) (mul f2 denX)))
      (add (scale (mu 2) boost) (scale (mu 3) (mul cubic denX))))

def correction (c : Cell) (w : Window) (tau : Nat) (upper : Bool) : Bi :=
  let rho := if w.scaled then scale (1/w.hi) Y else C 1
  let h := if upper then add hminus (C (126/10^8)) else hminus
  mul (mul rho h) (atom c w tau)

def total (c : Cell) (w : Window) (tau : Nat) (upper : Bool) : Bi :=
  add base (correction c w tau upper)

def coeffAdd {α : Type} (zero : α) (add : α → α → α) := IntRect.zipAdd (⟨zero, add, fun _ a => a⟩ : IntRect.Ops α)

private theorem coeffAdd_eval {a : Type} {f : a → ℝ} (z : a) (op : a → a → a)
    (h : ∀ a b, f (op a b) = f a + f b) (t : ℝ) :
    ∀ p q, MatchingCert.horner t f (coeffAdd z op p q) = MatchingCert.horner t f p + MatchingCert.horner t f q
  | [],_ => by simp [coeffAdd, IntRect.zipAdd, MatchingCert.horner]
  | _::_,[] => by simp [coeffAdd, IntRect.zipAdd, MatchingCert.horner]
  | a::as,b::bs => by
    change f (op a b) + t*MatchingCert.horner t f (coeffAdd z op as bs) = _
    rw [h, coeffAdd_eval z op h t as bs]
    simp only [MatchingCert.horner]
    ring

private theorem mapped {α β : Type} {f : α → ℝ} {g : β → ℝ} (F : α → β) (k z : ℝ)
    (h : ∀ a, g (F a) = k*f a) : ∀ cs, MatchingCert.horner z g (cs.map F) = k*MatchingCert.horner z f cs
  | [] => by simp [MatchingCert.horner]
  | a::as => by simp only [List.map_cons, MatchingCert.horner, h, mapped F k z h as]; ring

def scaled (s : Int) (P : IntPoly) : IntPoly := P.map (fun row => row.map (s * ·))
def mixed (a b : Nat) (P Q : IntPoly) : IntPoly :=
  coeffAdd [] (coeffAdd (0:Int) (·+·)) (scaled b P) (scaled a Q)

theorem mixed_eval (a b : Nat) (P Q : IntPoly) (y x : ℝ) :
    intEval (mixed a b P Q) y x = (b : ℝ)*intEval P y x + a*intEval Q y x := by
  have scale_eval (s : Int) := mapped (fun row : List Int => row.map (s * ·)) (s : ℝ) y
    (f := MatchingCert.horner x (fun i : Int => (i : ℝ))) (g := MatchingCert.horner x (fun i : Int => (i : ℝ)))
    (mapped (s * ·) (s : ℝ) x (Int.cast_mul s))
  unfold intEval mixed scaled
  rw [coeffAdd_eval _ _ (fun p q => coeffAdd_eval (0:Int) (·+·) Int.cast_add x p q),
    scale_eval, scale_eval]
  push_cast
  rfl

theorem positive_of_check {c : Cell} {w : Window} {tau : Nat} {u : Bool}
    {P Q : IntPoly} {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (ba : intBind a P (sub base (C eps)) = true) (bb : intBind b Q (correction c w tau u) = true)
    {y x : ℝ} (hz : 0 ≤ intEval (mixed a b P Q) y x) : 0 < eval (total c w tau u) y x := by
  rw [mixed_eval, intBind_sound a y x _ _ ba, intBind_sound b y x _ _ bb,
    eval_sub, eval_C] at hz
  unfold total
  rw [eval_add]
  have h : 0 ≤ (a : ℝ)*b * (eval base y x + eval (correction c w tau u) y x - (eps:ℝ)) :=
    by convert hz using 1 <;> ring
  have hd : (0 : ℝ) < (a : ℝ)*b := by positivity
  have e : (0 : ℝ) < (eps : ℝ) := by norm_num [eps]
  linarith [nonneg_of_mul_nonneg_right h hd]

end
end Riesz10S3.CellCert.WindowPoly
