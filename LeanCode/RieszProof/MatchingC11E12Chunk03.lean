import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part12 : AtNode par X Y [(0,1),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(0,1),(2,0),(1,0),(2,1),(0,0)] 3945836709359171153 fit (by decide +kernel)
theorem part13 : AtNode par X Y [(2,1),(1,0),(2,1),(0,0)] := piece par X Y [(2,1),(1,0),(2,1),(0,0)] 1034423280253024064083464 fit (by decide +kernel)
theorem part14 : AtNode par X Y [(0,0),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] := piece par X Y [(0,0),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] 3 fit (by decide +kernel)
theorem part15 : AtNode par X Y [(2,0),(0,1),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] := piece par X Y [(2,0),(0,1),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] 1036043428220483475878529 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
