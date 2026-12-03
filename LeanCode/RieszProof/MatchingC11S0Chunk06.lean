import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part24 : AtNode par X Y [(0,0),(1,1),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(0,0),(1,1),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] 15002859817888884816831642113117590120406828407162521419498332359373798302723258011171318042299219222496359456954593930625607285555265016842 fit (by decide +kernel)
theorem part25 : AtNode par X Y [(0,1),(1,1),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(0,1),(1,1),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] 26165892952006186402984133427910666 fit (by decide +kernel)
theorem part26 : AtNode par X Y [(0,1),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(0,1),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] 5 fit (by decide +kernel)
theorem part27 : AtNode par X Y [(1,1),(2,0),(2,0),(2,1),(1,0)] := piece par X Y [(1,1),(2,0),(2,0),(2,1),(1,0)] 5 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
