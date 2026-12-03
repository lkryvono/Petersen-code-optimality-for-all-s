import RieszProof.MatchingCertColumns
import S3N10.Hom

/-! Compare the marked part of the C12 polynomial directly with the
published physical harmonic slack for pattern zero. -/

namespace Riesz10S3.MatchingCert
open S3N10 N10Cert.EP2P2P2P2P2 Formula
noncomputable section

def markedAdjustment : Formula :=
  let z := var 0
  let u := var 1
  let v := var 2
  allColumns fun k i =>
    let a : ℚ := (((lines[k]?.getD [])[i]?.getD 0 : ℤ):ℚ) / 10^8
    let Z := power (1-z*z) k
    lit a * (lit (1/4) * Z * column k i 0 z + kernel z u v k * column k i 1 u +
      kernel z v u k * column k i 1 v) - lit (a*a/(16*eta)) * Z

def originalSlackExpr : Formula :=
  let p := cert.pat 0
  slackA formulaAlg cert p (locExpr p.t1 (var 0)) (locExpr p.t2 (var 1)) (locExpr p.t3 (var 2))

private theorem evalHom (x : Fin 3 → ℝ) :
    Hom formulaAlg (algR ℝ) (fun a b => Formula.value x a = b) where
  add h₁ h₂ := congrArg₂ (· + ·) h₁ h₂
  sub h₁ h₂ := congrArg₂ (· - ·) h₁ h₂
  mul h₁ h₂ := congrArg₂ (· * ·) h₁ h₂
  nat n := Rat.cast_natCast n

private theorem locValue (typ : Nat) (t : Formula) (x : Fin 3 → ℝ) :
    (locExpr typ t).value x = loc cert typ (t.value x) := by
  change (((1 / ((cert.iv typ).2 : ℚ) : ℚ) : ℝ) *
    ((((cert.q0 : ℚ) : ℝ) * t.value x) - ((((cert.iv typ).1 : ℚ) : ℝ)))) = _
  unfold loc
  push_cast
  ring

theorem originalSlack_value (z u v : ℝ) (hz : z < 1) (hu : u < 1) (hv : v < 1) :
    originalSlackExpr.value ![z,u,v] = 2 * SS cert *
     ((cert.q0-cert.q0*z)*(cert.q0-cert.q0*u)*(cert.q0-cert.q0*v)) *
     (lam cert (cert.pat 0) z u v - ((cert.pat 0).cst:ℝ)/2^40) := by
  let p := cert.pat 0
  let x := ![z,u,v]
  have r := (evalHom x).slackA cert p (locValue p.t1 (var 0) x)
    (locValue p.t2 (var 1) x) (locValue p.t3 (var 2) x)
  exact r.trans (slackA_eq cert (by decide) (by decide) p z u v hz hu hv
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

def recombinedSlack : Formula :=
  let z := var 0
  let u := var 1
  let v := var 2
  (1-z)*(1-u)*(1-v)*(common z u v-markedAdjustment-lit (eta*margin/40)) +
    lit (eta/16)*(1-u)*(1-v)

def scaledOriginalSlack := lit (eta / ((2*cert.c2*840*cert.c3*cert.q0^3:Nat):ℚ)) * originalSlackExpr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slack_coefficients : compileFormula recombinedSlack = compileFormula scaledOriginalSlack := by decide +kernel


end
end Riesz10S3.MatchingCert
