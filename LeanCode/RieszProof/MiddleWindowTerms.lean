import RieszProof.MiddleFixedTotals
import RieszProof.CellCertWindowTransfer

/-! Evaluation of the C9 tensor price at the Chebyshev variable of an actual
edge in the original labeled harmonic certificate. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments ScalarBivar

def windowLower (w : Window) (tau : ℕ) : ℚ := ((w.lower[tau]?.getD 0 : ℤ):ℚ)/10^10
def windowMu (w : Window) (i : ℕ) : ℝ := ((w.moments[i]?.getD 0 : ℕ):ℝ)/10^7
def windowSeventh (w : Window) : ℝ := (w.seventh : ℝ)/10^12

def windowDebit (w : Window) (t : ℝ) : ℝ :=
  windowMu w 0*cVal t + windowMu w 1*fVal t + windowMu w 2*(12*hVal t+5/12*jVal t-cVal t) +
  windowMu w 3*cubicVal t

def windowAtom (c : Cell) (w : Window) (X : Cloud) (i j : Fin 10) : ℝ :=
  let t := inner ℝ (X i) (X j)
  (1-(w.fraction:ℝ))*hVal t + windowSeventh w*((3*(1+t))^7-seventhMean) +
    fixedColumnsValue c (WindowPoly.columnRow w) X i j - windowLower w (c.lab.tyc i j) - windowDebit w t

private theorem cheb_eval (v a b : Bi) (y x : ℝ) (coeffs : List Int) :
    eval (WindowPoly.cheb v a b coeffs) y x =
      chebAcc (eval v y x) (eval a y x) (eval b y x) coeffs := by
  induction coeffs generalizing a b with
  | nil => simp [WindowPoly.cheb,chebAcc,eval_C]
  | cons k l ih =>
    simp only [WindowPoly.cheb,chebAcc,eval_add,eval_scale,ih,eval_sub,eval_mul]
    push_cast
    ring

private theorem eval_t (y t : ℝ) : eval WindowPoly.t y (3*(1+t)) = t := by
  norm_num [WindowPoly.t,eval_sub,eval_scale,eval_C,eval_X]; ring

private theorem interval_pos {C : Cert} {tau : ℕ} (hq : 0 < C.q0) (hw : 0 < (C.iv tau).2) :
    0 < ((edgeInterval C tau).2:ℝ) - ((edgeInterval C tau).1:ℝ) := by
  have hq' : 0 < (C.q0:ℝ) := by exact_mod_cast hq
  have hw' : 0 < ((C.iv tau).2:ℝ) := by exact_mod_cast hw
  unfold edgeInterval; push_cast
  field_simp [hq'.ne']
  linarith

private theorem cheb_coord {C : Cert} {tau : ℕ} (hq : 0 < C.q0) (hw : 0 < (C.iv tau).2)
    (t : ℝ) :
    ((1 / ((edgeInterval C tau).2-(edgeInterval C tau).1) : Rat):ℝ) *
      (2*t - (((edgeInterval C tau).1+(edgeInterval C tau).2:Rat):ℝ)) = 2*loc C tau t - 1 := by
  have hwidth := (interval_pos hq hw).ne'
  have hq' : (C.q0:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hw' : ((C.iv tau).2:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast
  unfold loc
  field_simp [hwidth,hw']
  unfold edgeInterval
  push_cast
  field_simp [hq',hw']
  ring

private theorem hden_eval {t : ℝ} (ht : t < 1) (y : ℝ) :
    eval WindowPoly.hden y (3*(1+t)) = ScalarBivar.denominator (3*(1+t))*hVal t := by
  norm_num [WindowPoly.hden,eval_sub,eval_mul,eval_C,eval_X,eval_scale,ScalarBivar.denominator,hVal]
  field_simp [sub_ne_zero.mpr ht.ne']; ring

private theorem contact_eval {t : ℝ} (ht : t < 1) (y : ℝ) :
    (1/6:ℝ)*eval WindowPoly.contacts y (3*(1+t)) =
      ScalarBivar.denominator (3*(1+t)) * (5/12*jVal t) := by
  norm_num [WindowPoly.contacts,eval_pow,eval_mul,eval_sub,eval_X,eval_C,
    ScalarBivar.denominator,jVal,CellCert.denominator,contactProduct]
  field_simp [sub_ne_zero.mpr ht.ne',show 23-t*18 ≠ 0 by linarith,show 23-18*t ≠ 0 by linarith]
  ring

theorem window_atom_eval {X : Cloud} (c : Cell) (w : Window) (i j : Fin 10) (y : ℝ)
    (hq : 0 < c.cert.q0) (hw : 0 < (c.cert.iv (c.lab.tyc i j)).2) (ht : inner ℝ (X i) (X j) < 1) :
    eval (WindowPoly.atom c w (c.lab.tyc i j)) y (3*(1+inner ℝ (X i) (X j))) /
      ScalarBivar.denominator (3*(1+inner ℝ (X i) (X j))) = windowAtom c w X i j := by
  let t := inner ℝ (X i) (X j)
  let τ := c.lab.tyc i j
  let x := 3*(1+t)
  let iv := edgeInterval c.cert τ
  let ξ := scale (1/(iv.2-iv.1)) (sub (scale 2 WindowPoly.t) (C (iv.1+iv.2)))
  have hξ : eval ξ y x = 2*loc c.cert τ t - 1 := by
    simp only [ξ,x,eval_scale,eval_sub,eval_t,eval_C,Rat.cast_ofNat]
    exact cheb_coord hq hw t
  have hc : eval (WindowPoly.cheb ξ (C 1) ξ (WindowPoly.coefficients c w τ)) y x =
      chebSeries (loc c.cert τ t) (WindowPoly.coefficients c w τ) := by
    rw [cheb_eval,hξ,eval_C]; norm_num [chebSeries]
  have he : eval WindowPoly.denX y x = ScalarBivar.denominator x := by
    norm_num [WindowPoly.denX,eval_mul,eval_sub,eval_X,eval_C,eval_scale,ScalarBivar.denominator]
  have hh : eval WindowPoly.hden y x = ScalarBivar.denominator x*hVal t := hden_eval ht y
  have hj : (1/6:ℝ)*eval WindowPoly.contacts y x = ScalarBivar.denominator x*(5/12*jVal t) := contact_eval ht y
  have hdn : ScalarBivar.denominator x ≠ 0 := by
    unfold ScalarBivar.denominator x; exact (mul_pos (by dsimp [t]; linarith only [ht]) (by dsimp [t]; linarith only [ht])).ne'
  apply (div_eq_iff hdn).mpr
  change eval (WindowPoly.atom c w τ) y x = windowAtom c w X i j * ScalarBivar.denominator x
  unfold WindowPoly.atom
  simp only [eval_sub,eval_add,eval_scale,eval_mul,eval_C] 
  change _ = windowAtom c w X i j * ScalarBivar.denominator x
  rw [show eval (WindowPoly.cheb ξ (C 1) ξ (WindowPoly.coefficients c w τ)) y x = _ from hc, he, hh]
  unfold WindowPoly.delta WindowPoly.c1 WindowPoly.f2 WindowPoly.cubic
  simp only [eval_sub,eval_add,eval_scale,eval_C,eval_pow,eval_X]
  have ht' : eval WindowPoly.t y x = t := eval_t y t
  rw [ht']
  push_cast
  unfold windowAtom windowDebit windowLower windowMu windowSeventh fixedColumnsValue
    WindowPoly.coefficients hVal cVal fVal cubicVal seventhMean at *
  dsimp only [τ, x, t] at *
  push_cast
  linear_combination -((((w.moments[2]?.getD 0 : Nat):ℝ)) / (10^7:ℝ)) * hj

end Riesz10S3.Middle