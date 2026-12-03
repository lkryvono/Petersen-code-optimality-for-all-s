import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part44 : AtNode par X Y [(1,1),(2,0),(0,0),(2,1),(1,1),(0,0)] := piece par X Y [(1,1),(2,0),(0,0),(2,1),(1,1),(0,0)] 216 fit (by decide +kernel)
theorem part45 : AtNode par X Y [(2,1),(0,0),(2,1),(1,1),(0,0)] := piece par X Y [(2,1),(0,0),(2,1),(1,1),(0,0)] 13849 fit (by decide +kernel)
theorem part46 : AtNode par X Y [(2,0),(1,0),(0,1),(2,1),(1,1),(0,0)] := piece par X Y [(2,0),(1,0),(0,1),(2,1),(1,1),(0,0)] 16163102517799992795224 fit (by decide +kernel)
theorem part47 : AtNode par X Y [(2,1),(1,0),(0,1),(2,1),(1,1),(0,0)] := piece par X Y [(2,1),(1,0),(0,1),(2,1),(1,1),(0,0)] 14872454694593 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
