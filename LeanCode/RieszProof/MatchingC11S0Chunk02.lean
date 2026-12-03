import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part8 : AtNode par X Y [(0,1),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(0,1),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 3 fit (by decide +kernel)
theorem part9 : AtNode par X Y [(2,1),(1,0),(2,0),(1,0)] := piece par X Y [(2,1),(1,0),(2,0),(1,0)] 235569710745 fit (by decide +kernel)
theorem part10 : AtNode par X Y [(2,0),(1,1),(2,0),(1,0)] := piece par X Y [(2,0),(1,1),(2,0),(1,0)] 235586520666 fit (by decide +kernel)
theorem part11 : AtNode par X Y [(2,1),(1,1),(2,0),(1,0)] := piece par X Y [(2,1),(1,1),(2,0),(1,0)] 1026767832486191714574545 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
