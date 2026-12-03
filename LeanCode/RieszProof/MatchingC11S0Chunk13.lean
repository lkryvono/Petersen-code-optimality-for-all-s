import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part52 : AtNode par X Y [(0,1),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(0,1),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] 5 fit (by decide +kernel)
theorem part53 : AtNode par X Y [(2,1),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(2,1),(1,0),(1,0),(2,0),(1,1)] 5 fit (by decide +kernel)
theorem part54 : AtNode par X Y [(2,0),(2,0),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(2,0),(2,0),(1,1),(1,0),(2,0),(1,1)] 3 fit (by decide +kernel)
theorem part55 : AtNode par X Y [(2,0),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(2,0),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] 898689 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
