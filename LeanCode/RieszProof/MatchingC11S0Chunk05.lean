import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part20 : AtNode par X Y [(0,1),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(0,1),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] 258221675061278370314556457812461121998215180449802 fit (by decide +kernel)
theorem part21 : AtNode par X Y [(0,1),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(0,1),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] 17665669604106658314292525831509845409963642892996910025657525249677322 fit (by decide +kernel)
theorem part22 : AtNode par X Y [(2,0),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(2,0),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] 5 fit (by decide +kernel)
theorem part23 : AtNode par X Y [(1,0),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(1,0),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] 5 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
