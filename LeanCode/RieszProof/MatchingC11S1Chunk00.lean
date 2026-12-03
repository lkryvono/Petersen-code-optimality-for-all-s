import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part0 : AtNode par X Y [(2,0),(2,0),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(2,0),(2,0),(2,0),(2,0),(1,0),(0,0)] 965056741516888 fit (by decide +kernel)
theorem part1 : AtNode par X Y [(0,0),(1,0),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(0,0),(1,0),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] 965057039081497 fit (by decide +kernel)
theorem part2 : AtNode par X Y [(0,1),(1,0),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(1,0),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] 965057060308041 fit (by decide +kernel)
theorem part3 : AtNode par X Y [(1,1),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] := piece par X Y [(1,1),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] 16190966245332527617024 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
