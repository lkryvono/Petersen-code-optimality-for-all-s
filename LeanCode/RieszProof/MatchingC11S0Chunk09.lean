import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part36 : AtNode par X Y [(2,1),(1,1),(1,0),(2,1),(2,1),(1,0)] := piece par X Y [(2,1),(1,1),(1,0),(2,1),(2,1),(1,0)] 66318040803944651381379208 fit (by decide +kernel)
theorem part37 : AtNode par X Y [(1,1),(2,1),(2,1),(1,0)] := piece par X Y [(1,1),(2,1),(2,1),(1,0)] 3 fit (by decide +kernel)
theorem part38 : AtNode par X Y [(1,0),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(1,0),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 43745042948592833096821008823141135701153808601843598837825574479012451448361665983046664852081330242 fit (by decide +kernel)
theorem part39 : AtNode par X Y [(2,0),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] := piece par X Y [(2,0),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
