import RieszProof.MatchingCertColumns
import RieszProof.MatchingC11Sound

/-! Polynomial identities connecting the C11 sign checks to the original
harmonic packed coefficients and physical Gram determinant. -/

namespace Riesz10S3.C11
open CAP.Bernstein N14.Box S3N10 Riesz10S3.MatchingCert Formula
noncomputable section

def packedExpr (P : Params) (p : Nat) : Formula :=
  rangeSum (fun k => rangeSum (fun j => rangeSum (fun i =>
    let z := coef P p (i+(P.n+1)*(j+(P.n+1)*k))
    if z = 0 then 0 else lit z * power (var 0) i * power (var 1) j * power (var 2) k)
      (P.n+1)) (P.n+1)) (P.n+1)

private theorem val_pow (x : Fin 3 → ℝ) (f : Formula) : ∀ n, (power f n).value x = (f.value x)^n
  | 0 => by change ((1:ℚ):ℝ) = _; simp
  | n+1 => by change f.value x * (power f n).value x = _; rw [val_pow x f n, pow_succ']

theorem packedExpr_real (P : Params) (p : Nat) (x y z : ℝ) :
    (packedExpr P p).value ![x,y,z] = pEval P p x y z := by
  simp only [packedExpr, rangeSum_value, pEval]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [h]
    change ((0:ℚ):ℝ) = _
    simp
  · change (((coef P p _ : ℤ) : ℚ) : ℝ) * _ * _ * _ = _
    simp only [val_pow, Rat.cast_intCast]
    rfl

def oldData (C : Cert) (Q : PatP) (p : Pat) := narrow Q Q.aW Q.r (kronH C Q p)

def numeratorDot (C : Cert) (typ : Nat) (s : Formula) :=
  lit (C.iv typ).1 + lit (C.iv typ).2 * s

def gramPoly (C : Cert) (p : Pat) : Formula :=
  let x := numeratorDot C p.t1 (var 0)
  let y := numeratorDot C p.t2 (var 1)
  let z := numeratorDot C p.t3 (var 2)
  let q := lit C.q0
  power q 3 + 2*x*y*z - q*(x*x+y*y+z*z)

def denominatorPoly (C : Cert) (p : Pat) : Formula :=
  let q := lit C.q0
  (q-numeratorDot C p.t1 (var 0)) * (q-numeratorDot C p.t2 (var 1)) *
    (q-numeratorDot C p.t3 (var 2))

def caseFactor (C : Cert) (byGram : Bool) : Nat := if byGram then C.q0^3 else 1

def targetExpr (C : Cert) (Q : PatP) (p : Pat) (den : Nat) (byGram : Bool) : Formula :=
  lit (den * caseFactor C byGram * 2^Q.r : Nat) * packedExpr Q.pH (oldData C Q p) -
   lit (2*C.c2*840*C.c3 : Nat) * denominatorPoly C p * (if byGram then gramPoly C p else 1)

def constraintExpr (C : Cert) (p : Pat) (gain : Nat) : Formula := -(lit gain * gramPoly C p)

def physicalGram (x y z : ℝ) := 1+2*x*y*z-x^2-y^2-z^2

private theorem val_dot (C : Cert) (typ : Nat) (s : Formula) (xs : Fin 3 → ℝ) :
    (numeratorDot C typ s).value xs = (C.iv typ).1 + (C.iv typ).2 * s.value xs := by
  change (((((C.iv typ).1 : ℚ)) : ℝ)) + (((((C.iv typ).2 : ℚ)) : ℝ)) * _ = _
  push_cast
  rfl

private theorem dot_loc (C : Cert) (typ : Nat) (x : ℝ) (h : 1 ≤ (C.iv typ).2) :
    (C.iv typ).1 + (C.iv typ).2 * loc C typ x = C.q0*x := by
  unfold loc
  field_simp [show ((C.iv typ).2 : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  ring

def arguments (C : Cert) (p : Pat) (x y z : ℝ) : Fin 3 → ℝ :=
  ![loc C p.t1 x, loc C p.t2 y, loc C p.t3 z]

private theorem eval_add (x : Fin 3 → ℝ) (a b : Formula) : (a+b).value x = a.value x + b.value x := rfl
private theorem eval_sub (x : Fin 3 → ℝ) (a b : Formula) : (a-b).value x = a.value x - b.value x := rfl
private theorem eval_mul (x : Fin 3 → ℝ) (a b : Formula) : (a*b).value x = a.value x * b.value x := rfl
private theorem eval_lit (x : Fin 3 → ℝ) (q : ℚ) : (lit q).value x = q := rfl
private theorem eval_two (x : Fin 3 → ℝ) : (2 : Formula).value x = 2 := by change ((2:ℚ):ℝ)=2; norm_num
private theorem eval_one (x : Fin 3 → ℝ) : (1 : Formula).value x = 1 := by change ((1:ℚ):ℝ)=1; norm_num

private theorem physical_factors (C : Cert) (p : Pat) (x y z : ℝ)
    (h1 : 1 ≤ (C.iv p.t1).2) (h2 : 1 ≤ (C.iv p.t2).2) (h3 : 1 ≤ (C.iv p.t3).2) :
    (gramPoly C p).value (arguments C p x y z) = (C.q0:ℝ)^3 * physicalGram x y z ∧
    (denominatorPoly C p).value (arguments C p x y z) =
      (C.q0-C.q0*x)*(C.q0-C.q0*y)*(C.q0-C.q0*z) := by
  have a : (numeratorDot C p.t1 (var 0)).value (arguments C p x y z) = C.q0*x :=
    (val_dot _ _ _ _).trans (dot_loc _ _ _ h1)
  have b : (numeratorDot C p.t2 (var 1)).value (arguments C p x y z) = C.q0*y :=
    (val_dot _ _ _ _).trans (dot_loc _ _ _ h2)
  have c : (numeratorDot C p.t3 (var 2)).value (arguments C p x y z) = C.q0*z :=
    (val_dot _ _ _ _).trans (dot_loc _ _ _ h3)
  simp only [gramPoly, denominatorPoly, eval_add, eval_sub, eval_mul, eval_lit, eval_two,
    val_pow, a,b,c, Rat.cast_natCast, physicalGram]
  constructor <;> first | rfl | trivial | ring

private theorem divided_margin {v den factor old B slack : ℝ}
    (hden : 0 < den) (hfactor : 0 < factor) (hB : 0 < B)
    (htarget : 0 ≤ den*factor*old - B*(factor*v)) (hupper : old ≤ B*slack) :
    v/den ≤ slack := by
  apply (div_le_iff₀ hden).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hB hfactor)
  nlinarith [mul_le_mul_of_nonneg_left hupper (mul_pos hden hfactor).le]

/-- Transfer both packed polynomial identities and the constrained sign to a
physical slack, at the original pattern's local coordinates. -/
theorem physical_sign (C : Cert) (Q : PatP) (p : Pat) (P : Params) (H G X Y : Nat)
    (den gain : Nat) (byGram : Bool) (hd : 0 < den) (hq : 1 ≤ C.q0) (hdq : 1 ≤ C.dq)
    (h1 : 1 ≤ (C.iv p.t1).2) (h2 : 1 ≤ (C.iv p.t2).2) (h3 : 1 ≤ (C.iv p.t3).2)
    (hm1 : p.s1 = 0 → 1 ≤ C.mult p.t1 p.s1 ∧ 840 / C.mult p.t1 p.s1 * C.mult p.t1 p.s1 = 840)
    (hm2 : p.s2 = 0 → 1 ≤ C.mult p.t2 p.s2 ∧ 840 / C.mult p.t2 p.s2 * C.mult p.t2 p.s2 = 840)
    (hm3 : p.s3 = 0 → 1 ≤ C.mult p.t3 p.s3 ∧ 840 / C.mult p.t3 p.s3 * C.mult p.t3 p.s3 = 840)
    (sizes : sizesOk C Q p = true)
    (hr : rootIs P H X = true) (gr : rootIs P G Y = true) (good : GoodT P P.A X [Y])
    (hb : ∀ a b c : ℝ, pEval P H a b c = (targetExpr C Q p den byGram).value ![a,b,c])
    (gb : ∀ a b c : ℝ, pEval P G a b c = (constraintExpr C p gain).value ![a,b,c])
    (x y z : ℝ) (box : inBox P (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z))
    (lx : 0 ≤ loc C p.t1 x) (ly : 0 ≤ loc C p.t2 y) (lz : 0 ≤ loc C p.t3 z)
    (hx : x < 1) (hy : y < 1) (hz : z < 1) (gram : 0 ≤ physicalGram x y z) :
    (if byGram then physicalGram x y z else 1)/den ≤ lam C p x y z - (p.cst:ℝ)/2^40 := by
  let xs := arguments C p x y z
  obtain ⟨eG,eD⟩ := physical_factors C p x y z h1 h2 h3
  have ep (T : Params) (t : Nat) : (packedExpr T t).value xs =
      pEval T t (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z) := packedExpr_real _ _ _ _ _
  have grd := gb (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z)
  change _ = -(((((gain:ℚ):ℝ))) * (gramPoly C p).value (arguments C p x y z)) at grd
  rw [eG, Rat.cast_natCast] at grd
  have feas := constrained_sign P H G X Y hr gr good _ _ _ box
    (grd.trans_le (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) gram))))
  have g := hb (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z)
  change _ = (targetExpr C Q p den byGram).value xs at g
  have upper := read_slack C Q p sizes Q.A _ _ _ lx ly lz
  rw [slackA_eq C hq hdq p x y z hx hy hz h1 h2 h3 hm1 hm2 hm3] at upper
  have qpos : (0:ℝ) < C.q0 := by exact_mod_cast hq
  have pos (t : ℝ) (ht : t < 1) : 0 < C.q0-C.q0*t := by nlinarith [mul_pos qpos (sub_pos.mpr ht)]
  have bpos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (SS_pos C hq hdq))
    (mul_pos (mul_pos (pos x hx) (pos y hy)) (pos z hz))
  have hden : (0:ℝ)<den := by exact_mod_cast hd
  have orig : pEval Q.pH (oldData C Q p) (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z) =
      pEval (bP Q.n Q.V (Q.aW-Q.r) Q.A) (narrow Q Q.aW Q.r (kronH C Q p))
        (loc C p.t1 x) (loc C p.t2 y) (loc C p.t3 z) := rfl
  have hSS : ((2*C.c2*840*C.c3 : Nat) : ℝ) = 2*SS C := by simp [SS]; ring
  change (gramPoly C p).value xs = _ at eG
  change (denominatorPoly C p).value xs = _ at eD
  cases byGram <;>
    simp only [targetExpr, caseFactor, Bool.false_eq_true, ↓reduceIte, eval_sub,
      eval_mul, eval_lit, Rat.cast_natCast, eval_one, ep, eG, eD, hSS, orig,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_one] at g ⊢ <;>
    push_cast at g <;> simp only [SS] at g upper bpos
  · apply divided_margin hden one_pos bpos _ upper
    nlinarith [feas, g]
  · apply divided_margin hden (pow_pos qpos 3) bpos _ upper
    nlinarith [feas, g]

end
end Riesz10S3.C11
