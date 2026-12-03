import RieszProof.MatchingC11S1Old
import RieszProof.MatchingC11Coeff
namespace Riesz10S3.C11.S1
open S3N10 N10Cert.S2 Riesz10S3.MatchingCert CAP.Bernstein N14.Box
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem HShape : fitsCube (compileFormula (correction cert (cert.pat 1) true)) (par.n+1) := by decide +kernel
theorem HSlice0 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 0 := by decide +kernel
theorem HSlice1 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 1 := by decide +kernel
theorem HSlice2 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 2 := by decide +kernel
theorem HSlice3 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 3 := by decide +kernel
theorem HSlice4 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 4 := by decide +kernel
theorem HSlice5 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 5 := by decide +kernel
theorem HSlice6 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 6 := by decide +kernel
theorem HSlice7 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 7 := by decide +kernel
theorem HSlice8 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 8 := by decide +kernel
theorem HSlice9 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 9 := by decide +kernel
theorem HSlice10 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 10 := by decide +kernel
theorem HSlice11 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 11 := by decide +kernel
theorem HSlice12 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 12 := by decide +kernel
theorem HSlice13 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 13 := by decide +kernel
theorem HSlice14 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 14 := by decide +kernel
theorem HSlice15 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 15 := by decide +kernel
theorem HSlice16 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 16 := by decide +kernel
theorem HSlice17 : ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) 17 := by decide +kernel
theorem HSlices : ∀ k : Fin 18, ties par H Q1.pH oldRaw (40000*caseFactor cert true*2^Q1.r) (compileFormula (correction cert (cert.pat 1) true)) k := by
  intro k
  fin_cases k
  · exact HSlice0
  · exact HSlice1
  · exact HSlice2
  · exact HSlice3
  · exact HSlice4
  · exact HSlice5
  · exact HSlice6
  · exact HSlice7
  · exact HSlice8
  · exact HSlice9
  · exact HSlice10
  · exact HSlice11
  · exact HSlice12
  · exact HSlice13
  · exact HSlice14
  · exact HSlice15
  · exact HSlice16
  · exact HSlice17
theorem target_identity (x y z : ℝ) : pEval par H x y z = (targetExpr cert Q1 (cert.pat 1) 40000 true).value ![x,y,z] := target_tied _ _ _ _ _ _ _ _ old_eq rfl HShape HSlices _ _ _

end
end Riesz10S3.C11.S1
