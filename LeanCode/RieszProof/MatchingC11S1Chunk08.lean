import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part32 : AtNode par X Y [(2,0),(0,0),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(2,0),(0,0),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 328391745024658144903484945621976989530998381585404937 fit (by decide +kernel)
theorem part33 : AtNode par X Y [(2,1),(0,0),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(2,1),(0,0),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 3 fit (by decide +kernel)
theorem part34 : AtNode par X Y [(0,1),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(0,1),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 62946811991760820432 fit (by decide +kernel)
theorem part35 : AtNode par X Y [(1,1),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(1,1),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 894488 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
