import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part56 : AtNode par X Y [(0,1),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(0,1),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 894553 fit (by decide +kernel)
theorem part57 : AtNode par X Y [(0,1),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(0,1),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 56985297 fit (by decide +kernel)
theorem part58 : AtNode par X Y [(2,1),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,1),(1,0),(2,0),(1,0),(0,1)] 57443928 fit (by decide +kernel)
theorem part59 : AtNode par X Y [(2,0),(1,1),(2,0),(1,0),(0,1)] := piece par X Y [(2,0),(1,1),(2,0),(1,0),(0,1)] 65709031113913767706861776 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
