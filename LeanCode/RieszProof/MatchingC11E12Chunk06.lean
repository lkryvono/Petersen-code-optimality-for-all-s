import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part24 : AtNode par X Y [(2,1),(0,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,1),(0,0),(2,0),(1,0),(0,1)] 61757584313233609 fit (by decide +kernel)
theorem part25 : AtNode par X Y [(0,1),(2,0),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(1,0),(0,1)] 16172373112143020397266 fit (by decide +kernel)
theorem part26 : AtNode par X Y [(1,0),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(1,0),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 3 fit (by decide +kernel)
theorem part27 : AtNode par X Y [(2,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(2,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 1035980017533340659527816 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
