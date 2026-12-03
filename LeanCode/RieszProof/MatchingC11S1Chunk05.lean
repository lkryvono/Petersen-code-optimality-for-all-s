import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part20 : AtNode par X Y [(1,1),(0,1),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(0,1),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] 1584904221492196594979692898500075530311031017505613766634815814622862587499665 fit (by decide +kernel)
theorem part21 : AtNode par X Y [(2,0),(0,0),(1,1),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(2,0),(0,0),(1,1),(0,0),(2,1),(1,0),(0,0)] 6407961110506750057460677666116869495357290545509946390057967234831753796784736356920219545404616 fit (by decide +kernel)
theorem part22 : AtNode par X Y [(2,1),(0,0),(1,1),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(2,1),(0,0),(1,1),(0,0),(2,1),(1,0),(0,0)] 956260964971016 fit (by decide +kernel)
theorem part23 : AtNode par X Y [(0,1),(1,1),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(0,1),(1,1),(0,0),(2,1),(1,0),(0,0)] 57455706 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
