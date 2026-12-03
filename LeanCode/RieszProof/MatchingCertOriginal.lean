import RieszProof.MatchingCertOriginalData

namespace Riesz10S3.MatchingCert
open S3N10 N10Cert.EP2P2P2P2P2 Formula
noncomputable section

private theorem base_from_cleared (a b c X Y M eta S : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a*b*c*(X-Y-M) + eta/16*b*c = eta*a*b*c*S) :
    X + eta/(16*a) = M + eta*S + Y := by
  have hmul : b*c*(a*(X-Y-M)+eta/16) = b*c*(eta*a*S) := by linear_combination h
  have e := mul_left_cancel₀ (mul_ne_zero hb hc) hmul
  calc X + eta/(16*a) = (a*X+eta/16)/a := by field_simp
       _ = _ := (div_eq_iff ha).2 (by linarith only [e])

private theorem val_add (xs : Fin 3 → ℝ) (a b : Formula) : (a+b).value xs = a.value xs+b.value xs := rfl
private theorem val_mul (xs : Fin 3 → ℝ) (a b : Formula) : (a*b).value xs = a.value xs*b.value xs := rfl
private theorem val_sub (xs : Fin 3 → ℝ) (a b : Formula) : (a-b).value xs = a.value xs-b.value xs := rfl
private theorem val_rat (xs : Fin 3 → ℝ) (q : ℚ) : (lit q).value xs = (q:ℝ) := rfl
private theorem val_one (xs : Fin 3 → ℝ) : (1:Formula).value xs = 1 := by change ((1:ℚ):ℝ)=1; norm_num
private theorem val_var (xs : Fin 3 → ℝ) (i : Fin 3) : (var i).value xs = xs i := rfl

theorem base_as_original_slack (dot : Edge → ℝ) (t : Triple)
    (hz : dotsOf dot t 0 < 1) (hu : dotsOf dot t 1 < 1) (hv : dotsOf dot t 2 < 1) :
    allocatedBase dot t =
      (eta*margin/40:ℚ) + (eta:ℝ)*(lam cert (cert.pat 0) (dotsOf dot t 0) (dotsOf dot t 1) (dotsOf dot t 2)
       - ((cert.pat 0).cst:ℝ)/2^40) + markedAdjustment.value (dotsOf dot t) := by
  let x := dotsOf dot t
  have h := eq_of_compiled _ _ slack_coefficients x
  let z := x 0
  let u := x 1
  let v := x 2
  have q : cert.q0 = 100 := rfl
  have nz : 1-z ≠ 0 := ne_of_gt (sub_pos.mpr hz)
  have nu : 1-u ≠ 0 := ne_of_gt (sub_pos.mpr hu)
  have nv : 1-v ≠ 0 := ne_of_gt (sub_pos.mpr hv)
  have nonzero : (SS cert) ≠ 0 := (SS_pos cert (by decide) (by decide)).ne'
  have raw : originalSlackExpr.value x = _ := originalSlack_value z u v hz hu hv
  simp only [recombinedSlack, scaledOriginalSlack, val_add, val_sub, val_mul, val_one, val_rat, val_var] at h
  rw [raw] at h
  change (1-z)*(1-u)*(1-v)*((common (var 0) (var 1) (var 2)).value x - markedAdjustment.value x -
    ((eta*margin/40:ℚ):ℝ)) + ((eta/16:ℚ):ℝ)*(1-u)*(1-v) = _ at h
  have er : (((eta / ((2*cert.c2*840*cert.c3*cert.q0^3:Nat):ℚ):ℚ):ℝ)) =
      (eta:ℝ)/(2*SS cert*100^3) := by unfold SS; rw [q]; push_cast; ring
  rw [er, q] at h
  have e16 : ((eta/16:ℚ):ℝ) = (eta:ℝ)/16 := by push_cast; rfl
  rw [e16] at h
  let S := lam cert (cert.pat 0) z u v - ((cert.pat 0).cst:ℝ)/2^40
  have cleared : (1-z)*(1-u)*(1-v)*((common (var 0) (var 1) (var 2)).value x - markedAdjustment.value x -
    ((eta*margin/40:ℚ):ℝ)) + (eta:ℝ)/16*(1-u)*(1-v) = (eta:ℝ)*(1-z)*(1-u)*(1-v)*S := by
    rw [h]
    dsimp only [S]
    push_cast
    field_simp [nonzero]
  exact base_from_cleared _ _ _ _ _ _ _ _ nz nu nv cleared

end
end Riesz10S3.MatchingCert
