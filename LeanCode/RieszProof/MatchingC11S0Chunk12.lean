import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part48 : AtNode par X Y [(1,0),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(1,0),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] 5 fit (by decide +kernel)
theorem part49 : AtNode par X Y [(2,0),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(2,0),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] 5 fit (by decide +kernel)
theorem part50 : AtNode par X Y [(0,0),(2,1),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(0,0),(2,1),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] 15002859817888884816831642113117590120406828373787723983234164196807562461479555980305343771939905119903160761651724263695882844782443110929 fit (by decide +kernel)
theorem part51 : AtNode par X Y [(0,1),(2,1),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(0,1),(2,1),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] 26165892952006186398480533800540177 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
