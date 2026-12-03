import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part64 : AtNode par X Y [(0,1),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(0,1),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 60847229304304822842295960089226 fit (by decide +kernel)
theorem part65 : AtNode par X Y [(0,1),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(1,0),(2,1),(1,0),(0,1)] 217 fit (by decide +kernel)
theorem part66 : AtNode par X Y [(2,1),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(1,0),(2,1),(1,0),(0,1)] 13912 fit (by decide +kernel)
theorem part67 : AtNode par X Y [(2,0),(0,0),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(2,0),(0,0),(1,1),(2,1),(1,0),(0,1)] 16172343904785112605209 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
