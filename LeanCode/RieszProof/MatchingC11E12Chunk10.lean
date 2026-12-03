import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part40 : AtNode par X Y [(2,1),(1,1),(0,1)] := piece par X Y [(2,1),(1,1),(0,1)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
