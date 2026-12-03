import RieszProof.MatchingC11S1Data
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part24 : AtNode par X Y [(2,0),(1,0),(1,0),(0,1),(2,1),(1,0),(0,0)] := piece par X Y [(2,0),(1,0),(1,0),(0,1),(2,1),(1,0),(0,0)] 6407961110506750057460677666062949602022989265920612359883927786561792600685860584860144472954049 fit (by decide +kernel)
theorem part25 : AtNode par X Y [(2,1),(1,0),(1,0),(0,1),(2,1),(1,0),(0,0)] := piece par X Y [(2,1),(1,0),(1,0),(0,1),(2,1),(1,0),(0,0)] 951862916624449 fit (by decide +kernel)
theorem part26 : AtNode par X Y [(1,1),(1,0),(0,1),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(1,0),(0,1),(2,1),(1,0),(0,0)] 57422874 fit (by decide +kernel)
theorem part27 : AtNode par X Y [(1,1),(0,1),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(0,1),(2,1),(1,0),(0,0)] 57521218 fit (by decide +kernel)
end
end Riesz10S3.C11.S1
