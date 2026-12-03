import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part32 : AtNode par X Y [(0,1),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(0,1),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] 6257774608858734441562311585718850006535778508993303935111805955124240959370628405199383856793 fit (by decide +kernel)
theorem part33 : AtNode par X Y [(1,1),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(1,1),(2,1),(2,0),(2,1),(1,0)] 3 fit (by decide +kernel)
theorem part34 : AtNode par X Y [(1,0),(1,0),(2,1),(2,1),(1,0)] := piece par X Y [(1,0),(1,0),(2,1),(2,1),(1,0)] 3 fit (by decide +kernel)
theorem part35 : AtNode par X Y [(2,0),(1,1),(1,0),(2,1),(2,1),(1,0)] := piece par X Y [(2,0),(1,1),(1,0),(2,1),(2,1),(1,0)] 57520648 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
