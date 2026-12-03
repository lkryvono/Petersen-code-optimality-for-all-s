import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part52 : AtNode par X Y [(1,0),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(1,0),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 211106232801568 fit (by decide +kernel)
theorem part53 : AtNode par X Y [(2,0),(1,0),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,0),(1,0),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 328391745024658144903484945621976989672896893018440768 fit (by decide +kernel)
theorem part54 : AtNode par X Y [(2,1),(1,0),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,1),(1,0),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 3 fit (by decide +kernel)
theorem part55 : AtNode par X Y [(1,1),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(1,1),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] 62942308392133449937 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
