import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part4 : AtNode par X Y [(0,0),(2,1),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(0,0),(2,1),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 55268723560081682330326545671356586860439537367657548128718741059578956709964975450792946598034290226766490475949648755093211433081843332680328 fit (by decide +kernel)
theorem part5 : AtNode par X Y [(0,1),(2,1),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(0,1),(2,1),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 3 fit (by decide +kernel)
theorem part6 : AtNode par X Y [(0,1),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(0,1),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 3 fit (by decide +kernel)
theorem part7 : AtNode par X Y [(0,1),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] := piece par X Y [(0,1),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
