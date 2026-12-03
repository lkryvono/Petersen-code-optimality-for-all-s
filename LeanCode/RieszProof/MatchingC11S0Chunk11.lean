import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part44 : AtNode par X Y [(2,1),(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(2,1),(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 3 fit (by decide +kernel)
theorem part45 : AtNode par X Y [(1,1),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(1,1),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 28434473317813305388068985636117128404530752649278398683770572139437551845378908213184274102381489403665713730 fit (by decide +kernel)
theorem part46 : AtNode par X Y [(0,1),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(0,1),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 258221675061278370314556457812461117494615553079313 fit (by decide +kernel)
theorem part47 : AtNode par X Y [(0,1),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(0,1),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 17665669604106658314269141805312550968464680794208277121369927030839313 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
