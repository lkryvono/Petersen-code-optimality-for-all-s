import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part32 : AtNode par X Y [(0,1),(2,0),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(1,1),(2,1),(1,0),(0,1)] 235605136921 fit (by decide +kernel)
theorem part33 : AtNode par X Y [(2,1),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(1,1),(2,1),(1,0),(0,1)] 235586499609 fit (by decide +kernel)
theorem part34 : AtNode par X Y [(2,0),(1,0),(0,0),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(2,0),(1,0),(0,0),(2,0),(2,0),(1,1),(0,1)] 235609006800 fit (by decide +kernel)
theorem part35 : AtNode par X Y [(2,1),(1,0),(0,0),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(2,1),(1,0),(0,0),(2,0),(2,0),(1,1),(0,1)] 4243378871933568539056451720 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
