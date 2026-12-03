import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part60 : AtNode par X Y [(2,1),(1,1),(2,0),(1,0),(0,1)] := piece par X Y [(2,1),(1,1),(2,0),(1,0),(0,1)] 250623997250129200192 fit (by decide +kernel)
theorem part61 : AtNode par X Y [(1,0),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(1,0),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 10938606932947575464438826918782756519159472751347279430824662751342691158914647281840797900223051136063362765288297490599878372724517202061804245122 fit (by decide +kernel)
theorem part62 : AtNode par X Y [(1,0),(0,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(1,0),(0,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 1280275434477698685442902780990059481885757248505410 fit (by decide +kernel)
theorem part63 : AtNode par X Y [(1,1),(0,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] := piece par X Y [(1,1),(0,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] 9138437741563814982714529955878437058398897393336860537491195439829282460003337787816842950397042397263516846782768285576773762 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
