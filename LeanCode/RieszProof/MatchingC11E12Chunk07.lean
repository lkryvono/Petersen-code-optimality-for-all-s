import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part28 : AtNode par X Y [(2,1),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 57521217 fit (by decide +kernel)
theorem part29 : AtNode par X Y [(0,1),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(1,0),(2,1),(1,0),(0,1)] 3 fit (by decide +kernel)
theorem part30 : AtNode par X Y [(2,1),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(1,0),(2,1),(1,0),(0,1)] 3 fit (by decide +kernel)
theorem part31 : AtNode par X Y [(0,0),(2,0),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(0,0),(2,0),(1,1),(2,1),(1,0),(0,1)] 252688931633158467737 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
