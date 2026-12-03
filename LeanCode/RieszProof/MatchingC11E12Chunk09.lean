import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part36 : AtNode par X Y [(1,1),(0,0),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(1,1),(0,0),(2,0),(2,0),(1,1),(0,1)] 3 fit (by decide +kernel)
theorem part37 : AtNode par X Y [(0,1),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(0,1),(2,0),(2,0),(1,1),(0,1)] 13977 fit (by decide +kernel)
theorem part38 : AtNode par X Y [(0,0),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(0,0),(2,1),(2,0),(1,1),(0,1)] 66318120246876034564722897 fit (by decide +kernel)
theorem part39 : AtNode par X Y [(0,1),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(0,1),(2,1),(2,0),(1,1),(0,1)] 965056873705681 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
