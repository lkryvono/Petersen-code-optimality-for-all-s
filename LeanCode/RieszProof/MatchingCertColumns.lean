import RieszProof.MatchingCertCompare
import RieszProof.MatchingCertRoot
import S3N10.Hom

/-! Bind the original S3N10 rooted forms to the normalized column polynomials
that the Section 8 numerator actually uses. -/

namespace Riesz10S3.MatchingCert
open S3N10 Formula N10Cert.EP2P2P2P2P2
noncomputable section

def formulaAlg : Alg Formula := ⟨(·+·), (·-·), (·*·), fun n => lit n⟩

private theorem eval_hom (x : Fin 3 → ℝ) :
    Hom formulaAlg (algR ℝ) (fun a b => Formula.value x a = b) where
  add h₁ h₂ := congrArg₂ (· + ·) h₁ h₂
  sub h₁ h₂ := congrArg₂ (· - ·) h₁ h₂
  mul h₁ h₂ := congrArg₂ (· * ·) h₁ h₂
  nat n := Rat.cast_natCast n

def locExpr (typ : Nat) (t : Formula) : Formula :=
  lit (1 / ((cert.iv typ).2 : ℚ)) * (lit cert.q0 * t - lit (cert.iv typ).1)

private theorem locExpr_value (typ : Nat) (t : Formula) (x : Fin 3 → ℝ) :
    (locExpr typ t).value x = loc cert typ (t.value x) := by
  change (((1 / ((cert.iv typ).2 : ℚ) : ℚ) : ℝ) *
    ((((cert.q0 : ℚ) : ℝ) * t.value x) - ((((cert.iv typ).1 : ℚ) : ℝ)))) = _
  unfold loc
  push_cast
  ring

def variableExpr (typ : Nat) (t : Formula) := mkVar formulaAlg cert typ (locExpr typ t)

def originalRoot (b g : Nat) : Formula :=
  lit (1/(cert.c2 : ℚ)) * rootedA formulaAlg cert 0 b g
    (variableExpr b (var 0)) (variableExpr g (var 1)) (lit cert.q0 * var 2)

theorem originalRoot_value (b g : Nat) (z u v : ℝ) :
    (originalRoot b g).value ![z,u,v] = sform cert 0 b g z u v := by
  let x := ![z,u,v]
  have hr := (eval_hom x).rootedA cert 0 b g
    ((eval_hom x).mkVar cert b (locExpr_value b (var 0) x))
    ((eval_hom x).mkVar cert g (locExpr_value g (var 1) x))
    ((eval_hom x).mul ((eval_hom x).nat cert.q0) (show (var 2).value x = v from rfl))
  change (rootedA formulaAlg cert 0 b g _ _ _).value x =
    rootedA (algR ℝ) cert 0 b g (varR cert b z) (varR cert g u) (cert.q0*v) at hr
  change (((1/(cert.c2 : ℚ) : ℚ) : ℝ)) * _ = _
  unfold sform
  apply Eq.trans (congrArg (fun y => (((1/(cert.c2 : ℚ) : ℚ) : ℝ)) * y) hr)
  change _ = _
  push_cast
  ring

def column (k i typ : Nat) (t : Formula) : Formula :=
  let blocks := cert.blocks[0]?.getD []
  let columns := blocks[k]?.getD []
  let col := columns[i]?.getD []
  series typ 0 t (col[typ]?.getD [])

def rangeSum (f : Nat → Formula) : Nat → Formula
  | 0 => 0
  | n+1 => rangeSum f n + f n

theorem rangeSum_value (x : Fin 3 → ℝ) (f : Nat → Formula) :
    ∀ n, (rangeSum f n).value x = ∑ i ∈ Finset.range n, (f i).value x
  | 0 => by change ((0 : ℚ) : ℝ) = _; simp
  | n+1 => by
    change (rangeSum f n).value x + (f n).value x = _
    rw [rangeSum_value _ _ n, Finset.sum_range_succ]

def allColumns (f : Nat → Nat → Formula) : Formula :=
  rangeSum (fun k => rangeSum (f k) 4) 7

def normalizedRoot (b g : Nat) : Formula :=
  allColumns fun k i => Formula.kernel (var 0) (var 1) (var 2) k *
    column k i b (var 0) * column k i g (var 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_columns_checked : ∀ b g : Fin 2,
    compileFormula (originalRoot b g) = compileFormula (normalizedRoot b g) := by decide +kernel

theorem root_columns (b g : Fin 2) (z u v : ℝ) :
    sform cert 0 b g z u v = ∑ k ∈ Finset.range 7, ∑ i ∈ Finset.range 4,
      legendre z u v k * (column k i b (var 0)).value ![z,u,v] *
        (column k i g (var 1)).value ![z,u,v] := by
  rw [← originalRoot_value]
  have h := eq_of_compiled _ _ (root_columns_checked b g) ![z,u,v]
  rw [h, normalizedRoot, allColumns, rangeSum_value]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rangeSum_value]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Formula.kernel (var 0) (var 1) (var 2) k).value ![z,u,v] * _ * _ = _
  rw [formula_kernel_eq]
  rfl

end
end Riesz10S3.MatchingCert
