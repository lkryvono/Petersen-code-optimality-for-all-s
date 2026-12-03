import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part68 : AtNode par X Y [(2,1),(0,0),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(0,0),(1,1),(2,1),(1,0),(0,1)] 14941308655304 fit (by decide +kernel)
theorem part69 : AtNode par X Y [(0,1),(1,1),(2,1),(1,0),(0,1)] := piece par X Y [(0,1),(1,1),(2,1),(1,0),(0,1)] 4204772320087413503750931658 fit (by decide +kernel)
theorem part70 : AtNode par X Y [(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(2,0),(2,0),(1,1),(0,1)] 62654078016940065306 fit (by decide +kernel)
theorem part71 : AtNode par X Y [(0,0),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(0,0),(2,1),(2,0),(1,1),(0,1)] 1128868748056868343375678751335548113 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
