import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part16 : AtNode par X Y [(2,1),(0,1),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] := piece par X Y [(2,1),(0,1),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] 57521160 fit (by decide +kernel)
theorem part17 : AtNode par X Y [(1,1),(2,0),(0,0),(1,1),(2,1),(0,0)] := piece par X Y [(1,1),(2,0),(0,0),(1,1),(2,1),(0,0)] 3 fit (by decide +kernel)
theorem part18 : AtNode par X Y [(2,1),(0,0),(1,1),(2,1),(0,0)] := piece par X Y [(2,1),(0,0),(1,1),(2,1),(0,0)] 3 fit (by decide +kernel)
theorem part19 : AtNode par X Y [(1,0),(2,0),(0,1),(1,1),(2,1),(0,0)] := piece par X Y [(1,0),(2,0),(0,1),(1,1),(2,1),(0,0)] 252547067762786448024 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
