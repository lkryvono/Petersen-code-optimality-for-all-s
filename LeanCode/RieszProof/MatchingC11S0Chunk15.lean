import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part60 : AtNode par X Y [(2,0),(2,0),(1,1),(2,0),(1,1)] := piece par X Y [(2,0),(2,0),(1,1),(2,0),(1,1)] 3 fit (by decide +kernel)
theorem part61 : AtNode par X Y [(1,0),(2,1),(2,0),(1,1),(2,0),(1,1)] := piece par X Y [(1,0),(2,1),(2,0),(1,1),(2,0),(1,1)] 57521168 fit (by decide +kernel)
theorem part62 : AtNode par X Y [(1,1),(2,1),(2,0),(1,1),(2,0),(1,1)] := piece par X Y [(1,1),(2,1),(2,0),(1,1),(2,0),(1,1)] 66318114735036684067774544 fit (by decide +kernel)
theorem part63 : AtNode par X Y [(2,1),(1,1),(2,0),(1,1)] := piece par X Y [(2,1),(1,1),(2,0),(1,1)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
