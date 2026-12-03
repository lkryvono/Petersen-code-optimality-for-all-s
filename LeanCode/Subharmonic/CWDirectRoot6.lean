import Subharmonic.CWDirectMatrices6Roots
import Subharmonic.CWData6
import Subharmonic.CWRoot

/-! Rooted harmonic part of the sharp moment certificate. -/
namespace Subharmonic.CWDirectRoot6
open CWThreePoint CWPolynomial

private def p0 (i : Fin 8) : Poly := CWData6.root_0_basis[i.val]!
private abbrev A0 := CWDirectMatrices6.root_0
private noncomputable def F0 : Price := block 0 (A0.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p0 i) t 0 0)
private theorem F0_psd : RootPSD F0 :=
  block_psd (by decide) _ CWDirectMatrices6.root_0_psd _

private def p1 (i : Fin 8) : Poly := CWData6.root_1_basis[i.val]!
private abbrev A1 := CWDirectMatrices6.root_1
private noncomputable def F1 : Price := block 1 (A1.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p1 i) t 0 0)
private theorem F1_psd : RootPSD F1 :=
  block_psd (by decide) _ CWDirectMatrices6.root_1_psd _

private def p2 (i : Fin 6) : Poly := CWData6.root_2_basis[i.val]!
private abbrev A2 := CWDirectMatrices6.root_2
private noncomputable def F2 : Price := block 2 (A2.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p2 i) t 0 0)
private theorem F2_psd : RootPSD F2 :=
  block_psd (by decide) _ CWDirectMatrices6.root_2_psd _

private def p3 (i : Fin 6) : Poly := CWData6.root_3_basis[i.val]!
private abbrev A3 := CWDirectMatrices6.root_3
private noncomputable def F3 : Price := block 3 (A3.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p3 i) t 0 0)
private theorem F3_psd : RootPSD F3 :=
  block_psd (by decide) _ CWDirectMatrices6.root_3_psd _

private def p4 (i : Fin 4) : Poly := CWData6.root_4_basis[i.val]!
private abbrev A4 := CWDirectMatrices6.root_4
private noncomputable def F4 : Price := block 4 (A4.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p4 i) t 0 0)
private theorem F4_psd : RootPSD F4 :=
  block_psd (by decide) _ CWDirectMatrices6.root_4_psd _

private def p5 (i : Fin 3) : Poly := CWData6.root_5_basis[i.val]!
private abbrev A5 := CWDirectMatrices6.root_5
private noncomputable def F5 : Price := block 5 (A5.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p5 i) t 0 0)
private theorem F5_psd : RootPSD F5 :=
  block_psd (by decide) _ CWDirectMatrices6.root_5_psd _

private def p6 (i : Fin 2) : Poly := CWData6.root_6_basis[i.val]!
private abbrev A6 := CWDirectMatrices6.root_6
private noncomputable def F6 : Price := block 6 (A6.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p6 i) t 0 0)
private theorem F6_psd : RootPSD F6 :=
  block_psd (by decide) _ CWDirectMatrices6.root_6_psd _

private def p7 (i : Fin 1) : Poly := CWData6.root_7_basis[i.val]!
private abbrev A7 := CWDirectMatrices6.root_7
private noncomputable def F7 : Price := block 7 (A7.map (Rat.cast : ℚ → ℝ))
  (fun i t => eval (p7 i) t 0 0)
private theorem F7_psd : RootPSD F7 :=
  block_psd (by decide) _ CWDirectMatrices6.root_7_psd _

noncomputable def F (u v w : ℝ) : ℝ := F0 u v w + F1 u v w + F2 u v w + F3 u v w + F4 u v w + F5 u v w + F6 u v w + F7 u v w

theorem positive : RootPSD F := (((((((F0_psd.add F1_psd).add F2_psd).add F3_psd).add F4_psd).add F5_psd).add F6_psd).add F7_psd)

def polynomial : Poly := (add (add (add (add (add (add (add (RootPolynomial.blockPoly 0 A0 p0) (RootPolynomial.blockPoly 1 A1 p1)) (RootPolynomial.blockPoly 2 A2 p2)) (RootPolynomial.blockPoly 3 A3 p3)) (RootPolynomial.blockPoly 4 A4 p4)) (RootPolynomial.blockPoly 5 A5 p5)) (RootPolynomial.blockPoly 6 A6 p6)) (RootPolynomial.blockPoly 7 A7 p7))

theorem eval_polynomial (u v w : ℝ) : eval polynomial u v w = F u v w := by
  simp only [polynomial, eval_add, RootPolynomial.eval_blockPoly]
  rfl

end Subharmonic.CWDirectRoot6
