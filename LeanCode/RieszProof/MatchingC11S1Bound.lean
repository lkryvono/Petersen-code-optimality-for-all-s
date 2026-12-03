import RieszProof.MatchingC11S1
import RieszProof.MatchingC11S1HTie
import RieszProof.MatchingC11S1GTie
namespace Riesz10S3.C11.S1
open S3N10 N10Cert.S2 Riesz10S3.MatchingCert CAP.Bernstein N14.Box
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem bound (x y z : ℝ)
    (hx : InIv cert (cert.pat 1).t1 x) (hy : InIv cert (cert.pat 1).t2 y)
    (hz : InIv cert (cert.pat 1).t3 z)
    (hg : 0 ≤ physicalGram x y z) :
    physicalGram x y z/40000 ≤ lam cert (cert.pat 1) x y z - ((cert.pat 1).cst : ℝ)/2^40 := by
  have bx : -90 ≤ 100*x ∧ 100*x ≤ 57 := by convert hx using 1 <;> norm_num [S3N10.InIv, Cert.iv, Cert.pat,cert, nthD]
  have yb : -90 ≤ 100*y ∧ 100*y ≤ 57 := by convert hy using 1 <;> norm_num [S3N10.InIv, Cert.iv, Cert.pat,cert, nthD]
  have bz : -90 ≤ 100*z ∧ 100*z ≤ 57 := by convert hz using 1 <;> norm_num [S3N10.InIv, Cert.iv, Cert.pat,cert, nthD]
  apply physical_sign cert Q1 (cert.pat 1) par H G X Y 40000 19524033927614189430374400000000000000000000000000000000000000000000 true (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ hroot groot good target_identity gram_identity x y z ?_ (hx.loc (by decide)).1 (hy.loc (by decide)).1 (hz.loc (by decide)).1 (by linarith [bx.2]) (by linarith [yb.2]) (by linarith [bz.2]) hg
  · have ok := root1
    change ((sizesOk _ _ _ && _) && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact ok.1.1
  · norm_num [inBox,loc,par,cert,Cert.iv,Cert.pat,nthD,Set.mem_Icc]
    exact ⟨⟨by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2], by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2]⟩, ⟨by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2], by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2]⟩, ⟨by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2], by linarith [bx.1, bx.2, yb.1, yb.2, bz.1, bz.2]⟩⟩

end
end Riesz10S3.C11.S1
