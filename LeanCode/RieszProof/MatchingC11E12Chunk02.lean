import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part8 : AtNode par X Y [(1,1),(0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(1,1),(0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] 1491969713707030971018272044913967762080607441691694111422399616228097897211241706824345 fit (by decide +kernel)
theorem part9 : AtNode par X Y [(0,1),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(0,1),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] 107421819100335283061979568003501343395932440486624314639948280493312439621764469492089496 fit (by decide +kernel)
theorem part10 : AtNode par X Y [(2,1),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(2,1),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] 4010725684169912747656 fit (by decide +kernel)
theorem part11 : AtNode par X Y [(1,1),(0,0),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(1,1),(0,0),(2,0),(1,0),(2,1),(0,0)] 15052122195650 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
