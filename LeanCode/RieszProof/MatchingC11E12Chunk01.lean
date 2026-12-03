import RieszProof.MatchingC11E12Data
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part4 : AtNode par X Y [(1,1),(2,0),(1,0),(1,1),(2,0),(0,0)] := piece par X Y [(1,1),(2,0),(1,0),(1,1),(2,0),(0,0)] 960587074973722 fit (by decide +kernel)
theorem part5 : AtNode par X Y [(2,1),(1,0),(1,1),(2,0),(0,0)] := piece par X Y [(2,1),(1,0),(1,1),(2,0),(0,0)] 61758126550758080 fit (by decide +kernel)
theorem part6 : AtNode par X Y [(1,1),(1,1),(2,0),(0,0)] := piece par X Y [(1,1),(1,1),(2,0),(0,0)] 16163151956102997704914 fit (by decide +kernel)
theorem part7 : AtNode par X Y [(1,0),(0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] := piece par X Y [(1,0),(0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] 224253089974170771312211085782135031839252218361820043894924764064999481900416545542037666155961406755891350659559935403225730258586153686111608331745130401851195975197150922145707185461457926567682 fit (by decide +kernel)
end
end Riesz10S3.C11.E12
