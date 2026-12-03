import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part4 : AtNode par X Y [(0,1),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] 1036222076690019784073801 fit (by decide +kernel)
theorem part5 : AtNode par X Y [(2,1),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(2,1),(2,0),(2,0),(1,0),(0,0)] 1034820135474184082527752 fit (by decide +kernel)
theorem part6 : AtNode par X Y [(2,0),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(2,0),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 3 fit (by decide +kernel)
theorem part7 : AtNode par X Y [(0,0),(2,1),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(0,0),(2,1),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 271611911272198941308520247825 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
