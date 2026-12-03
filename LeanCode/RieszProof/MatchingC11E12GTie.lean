import RieszProof.MatchingC11E12Data
import RieszProof.MatchingC11Coeff
namespace Riesz10S3.C11.E12
open S3N10 N10Cert.EP3P2P2 Riesz10S3.MatchingCert CAP.Bernstein N14.Box
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem GShape : fitsCube (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) (par.n+1) := by decide +kernel
theorem GSlice0 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 0 := by decide +kernel
theorem GSlice1 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 1 := by decide +kernel
theorem GSlice2 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 2 := by decide +kernel
theorem GSlice3 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 3 := by decide +kernel
theorem GSlice4 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 4 := by decide +kernel
theorem GSlice5 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 5 := by decide +kernel
theorem GSlice6 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 6 := by decide +kernel
theorem GSlice7 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 7 := by decide +kernel
theorem GSlice8 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 8 := by decide +kernel
theorem GSlice9 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 9 := by decide +kernel
theorem GSlice10 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 10 := by decide +kernel
theorem GSlice11 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 11 := by decide +kernel
theorem GSlice12 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 12 := by decide +kernel
theorem GSlice13 : ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) 13 := by decide +kernel
theorem GSlices : ∀ k : Fin 14, ties par G par G 0 (compileFormula (Formula.lit 1743217314965552627712000000000000000000000000000000 * gramPoly cert (cert.pat 12))) k := by
  intro k
  fin_cases k
  · exact GSlice0
  · exact GSlice1
  · exact GSlice2
  · exact GSlice3
  · exact GSlice4
  · exact GSlice5
  · exact GSlice6
  · exact GSlice7
  · exact GSlice8
  · exact GSlice9
  · exact GSlice10
  · exact GSlice11
  · exact GSlice12
  · exact GSlice13
theorem gram_identity (x y z : ℝ) : pEval par G x y z = (constraintExpr cert (cert.pat 12) 1743217314965552627712000000000000000000000000000000).value ![x,y,z] := gram_tied _ _ _ _ _ GShape GSlices _ _ _

end
end Riesz10S3.C11.E12
