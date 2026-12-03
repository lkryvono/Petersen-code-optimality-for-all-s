import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part28 : AtNode par X Y [(1,0),(1,0),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(1,0),(1,0),(2,1),(2,0),(2,1),(1,0)] 3 fit (by decide +kernel)
theorem part29 : AtNode par X Y [(1,0),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(1,0),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] 898626 fit (by decide +kernel)
theorem part30 : AtNode par X Y [(2,0),(1,1),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(2,0),(1,1),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] 964985793316040 fit (by decide +kernel)
theorem part31 : AtNode par X Y [(2,1),(1,1),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] := piece par X Y [(2,1),(1,1),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] 355713299878921587357115712622711932450324028709195283297195772427786579551303304 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
