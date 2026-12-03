import Subharmonic.CWMatrices5
import Subharmonic.CWData5
import Subharmonic.CWRoot

/-! Rooted harmonic part of the sharp moment certificate. -/
namespace Subharmonic.CWRoot5
open CWThreePoint CWPolynomial

private def p0 (i : Fin 4) : Poly := CWData5.root_0_basis[i.val]!
private abbrev A0 := CWMatrices5.root_0
private noncomputable def F0 : Price := block 0 (A0.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p0 i) t 0 0)
private theorem F0_psd : RootPSD F0 :=
  block_psd (by decide) _ CWMatrices5.root_0_psd _

private def p1 (i : Fin 4) : Poly := CWData5.root_1_basis[i.val]!
private abbrev A1 := CWMatrices5.root_1
private noncomputable def F1 : Price := block 1 (A1.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p1 i) t 0 0)
private theorem F1_psd : RootPSD F1 :=
  block_psd (by decide) _ CWMatrices5.root_1_psd _

private def p2 (i : Fin 2) : Poly := CWData5.root_2_basis[i.val]!
private abbrev A2 := CWMatrices5.root_2
private noncomputable def F2 : Price := block 2 (A2.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p2 i) t 0 0)
private theorem F2_psd : RootPSD F2 :=
  block_psd (by decide) _ CWMatrices5.root_2_psd _

private def p3 (i : Fin 2) : Poly := CWData5.root_3_basis[i.val]!
private abbrev A3 := CWMatrices5.root_3
private noncomputable def F3 : Price := block 3 (A3.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p3 i) t 0 0)
private theorem F3_psd : RootPSD F3 :=
  block_psd (by decide) _ CWMatrices5.root_3_psd _

noncomputable def F (u v w : ℝ) : ℝ := F0 u v w + F1 u v w + F2 u v w + F3 u v w

theorem positive : RootPSD F := (((F0_psd.add F1_psd).add F2_psd).add F3_psd)

def polynomial : Poly := (add (add (add (RootPolynomial.blockPoly 0 A0 p0) (RootPolynomial.blockPoly 1 A1 p1)) (RootPolynomial.blockPoly 2 A2 p2)) (RootPolynomial.blockPoly 3 A3 p3))

theorem eval_polynomial (u v w : ℝ) : eval polynomial u v w = F u v w := by
  simp only [polynomial, eval_add, RootPolynomial.eval_blockPoly]
  rfl

end Subharmonic.CWRoot5
