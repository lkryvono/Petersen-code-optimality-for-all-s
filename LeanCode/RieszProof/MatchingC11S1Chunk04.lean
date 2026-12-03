import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part16 : AtNode par X Y [(1,1),(1,1),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(1,1),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] 996124180632932877514 fit (by decide +kernel)
theorem part17 : AtNode par X Y [(1,0),(0,0),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,0),(0,0),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] 7926331221075055071671046230009850315729510835971107934430412667130757369673613463506137375174978849649083018 fit (by decide +kernel)
theorem part18 : AtNode par X Y [(1,1),(0,0),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(0,0),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] 101433870174117186837179503885709602027998022749658310397121789640813831199789202 fit (by decide +kernel)
theorem part19 : AtNode par X Y [(1,0),(0,1),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,0),(0,1),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] 996124180632932881602 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
