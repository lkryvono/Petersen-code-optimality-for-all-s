import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part28 : AtNode par X Y [(1,0),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(1,0),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] 28571576878545650199050075240681226 fit (by decide +kernel)
theorem part29 : AtNode par X Y [(0,0),(1,1),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(0,0),(1,1),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] 16190970787893845497026 fit (by decide +kernel)
theorem part30 : AtNode par X Y [(0,1),(1,1),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(0,1),(1,1),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] 235609069074 fit (by decide +kernel)
theorem part31 : AtNode par X Y [(0,0),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] := piece par X Y [(0,0),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] 211106232801569 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
