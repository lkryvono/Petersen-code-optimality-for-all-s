import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part72 : AtNode par X Y [(0,1),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(0,1),(2,1),(2,0),(1,1),(0,1)] 4204768778200839268927845969 fit (by decide +kernel)
theorem part73 : AtNode par X Y [(2,1),(1,1),(0,1)] := piece par X Y [(2,1),(1,1),(0,1)] 894552 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
