import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part36 : AtNode par X Y [(1,1),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(1,1),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 56727248 fit (by decide +kernel)
theorem part37 : AtNode par X Y [(2,1),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(2,1),(0,0),(2,0),(1,1),(0,0)] 57415193 fit (by decide +kernel)
theorem part38 : AtNode par X Y [(2,0),(0,1),(2,0),(1,1),(0,0)] := piece par X Y [(2,0),(0,1),(2,0),(1,1),(0,0)] 65406799658979263958065873 fit (by decide +kernel)
theorem part39 : AtNode par X Y [(2,1),(0,1),(2,0),(1,1),(0,0)] := piece par X Y [(2,1),(0,1),(2,0),(1,1),(0,0)] 249489090135441904649 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
