import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part20 : AtNode par X Y [(1,1),(2,0),(0,1),(1,1),(2,1),(0,0)] := piece par X Y [(1,1),(2,0),(0,1),(1,1),(2,1),(0,0)] 235603035736 fit (by decide +kernel)
theorem part21 : AtNode par X Y [(2,1),(0,1),(1,1),(2,1),(0,0)] := piece par X Y [(2,1),(0,1),(1,1),(2,1),(0,0)] 235588564056 fit (by decide +kernel)
theorem part22 : AtNode par X Y [(0,0),(2,0),(0,0),(2,0),(1,0),(0,1)] := piece par X Y [(0,0),(2,0),(0,0),(2,0),(1,0),(0,1)] 525284428234938045654310763312287882262414334695684613279684637618127972617286050504312121162322108271989886427201 fit (by decide +kernel)
theorem part23 : AtNode par X Y [(0,1),(2,0),(0,0),(2,0),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(0,0),(2,0),(1,0),(0,1)] 960588148978266 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
