import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part0 : AtNode par X Y [(2,0),(1,0),(2,0),(0,0)] := piece par X Y [(2,0),(1,0),(2,0),(0,0)] 66242482111521289868707522 fit (by decide +kernel)
theorem part1 : AtNode par X Y [(0,0),(2,1),(1,0),(2,0),(0,0)] := piece par X Y [(0,0),(2,1),(1,0),(2,0),(0,0)] 3898715975962604225 fit (by decide +kernel)
theorem part2 : AtNode par X Y [(0,1),(2,1),(1,0),(2,0),(0,0)] := piece par X Y [(0,1),(2,1),(1,0),(2,0),(0,0)] 235340575433 fit (by decide +kernel)
theorem part3 : AtNode par X Y [(1,0),(2,0),(1,0),(1,1),(2,0),(0,0)] := piece par X Y [(1,0),(2,0),(1,0),(1,1),(2,0),(0,0)] 525284428234938045654310763312287882262414334695684613279684637618127972617248906110660377639174220003498576454152 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
