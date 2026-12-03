import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part8 : AtNode par X Y [(0,1),(2,1),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(2,1),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 57521225 fit (by decide +kernel)
theorem part9 : AtNode par X Y [(2,1),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(2,1),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 965057041172104 fit (by decide +kernel)
theorem part10 : AtNode par X Y [(1,1),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(1,1),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 3 fit (by decide +kernel)
theorem part11 : AtNode par X Y [(0,1),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
