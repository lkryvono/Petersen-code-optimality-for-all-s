import RieszProof.MatchingC11E12Old
import RieszProof.MatchingC11Coeff
namespace Riesz10S3.C11.E12
open S3N10 N10Cert.EP3P2P2 Riesz10S3.MatchingCert CAP.Bernstein N14.Box
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem HShape : fitsCube (compileFormula (correction cert (cert.pat 12) false)) (par.n+1) := by decide +kernel
theorem HSlice0 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 0 := by decide +kernel
theorem HSlice1 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 1 := by decide +kernel
theorem HSlice2 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 2 := by decide +kernel
theorem HSlice3 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 3 := by decide +kernel
theorem HSlice4 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 4 := by decide +kernel
theorem HSlice5 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 5 := by decide +kernel
theorem HSlice6 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 6 := by decide +kernel
theorem HSlice7 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 7 := by decide +kernel
theorem HSlice8 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 8 := by decide +kernel
theorem HSlice9 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 9 := by decide +kernel
theorem HSlice10 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 10 := by decide +kernel
theorem HSlice11 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 11 := by decide +kernel
theorem HSlice12 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 12 := by decide +kernel
theorem HSlice13 : ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) 13 := by decide +kernel
theorem HSlices : ∀ k : Fin 14, ties par H Q12.pH oldRaw (20000*caseFactor cert false*2^Q12.r) (compileFormula (correction cert (cert.pat 12) false)) k := by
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
theorem target_identity (x y z : ℝ) : pEval par H x y z = (targetExpr cert Q12 (cert.pat 12) 20000 false).value ![x,y,z] := target_tied _ _ _ _ _ _ _ _ old_eq rfl HShape HSlices _ _ _

end
end Riesz10S3.C11.E12
