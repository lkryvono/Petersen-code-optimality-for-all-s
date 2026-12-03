import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part48 : AtNode par X Y [(1,1),(0,1),(2,1),(1,1),(0,0)] := piece par X Y [(1,1),(0,1),(2,1),(1,1),(0,0)] 4185731157338307442226861250 fit (by decide +kernel)
theorem part49 : AtNode par X Y [(0,0),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(0,0),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] 28571576878545650203553674868051714 fit (by decide +kernel)
theorem part50 : AtNode par X Y [(1,0),(0,1),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(1,0),(0,1),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] 16190970784044479218890 fit (by decide +kernel)
theorem part51 : AtNode par X Y [(1,1),(0,1),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] := piece par X Y [(1,1),(0,1),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] 235608802898 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
