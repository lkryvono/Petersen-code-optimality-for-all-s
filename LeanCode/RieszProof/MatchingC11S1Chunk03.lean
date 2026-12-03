import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part12 : AtNode par X Y [(1,1),(0,0),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(1,1),(0,0),(2,1),(2,0),(1,0),(0,0)] 16117003629742774879752 fit (by decide +kernel)
theorem part13 : AtNode par X Y [(0,1),(2,1),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(2,1),(2,0),(1,0),(0,0)] 1035630249668911450075657 fit (by decide +kernel)
theorem part14 : AtNode par X Y [(1,0),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,0),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] 3 fit (by decide +kernel)
theorem part15 : AtNode par X Y [(1,0),(1,1),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,0),(1,1),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] 7926331221075055071671046229535565918213463699516161179834815304550664865280573271155996691328531408500441218 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
