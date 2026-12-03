import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part0 : AtNode par X Y [(1,0),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(1,0),(2,0),(1,0),(2,0),(1,0)] 97230091024932906 fit (by decide +kernel)
theorem part1 : AtNode par X Y [(2,0),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(2,0),(1,1),(2,0),(1,0),(2,0),(1,0)] 94951260758352 fit (by decide +kernel)
theorem part2 : AtNode par X Y [(1,0),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(1,0),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 898074 fit (by decide +kernel)
theorem part3 : AtNode par X Y [(2,0),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(2,0),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 217 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
