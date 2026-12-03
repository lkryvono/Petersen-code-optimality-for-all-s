import RieszProof.MatchingC11S0Data
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part56 : AtNode par X Y [(1,0),(2,1),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(1,0),(2,1),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] 964918147613392 fit (by decide +kernel)
theorem part57 : AtNode par X Y [(1,1),(2,1),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(1,1),(2,1),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] 355713299878919902360449015707350621342724384152130020798148042071237093807994448 fit (by decide +kernel)
theorem part58 : AtNode par X Y [(0,1),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(0,1),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] 6257774608858704798787466832772821572363616284888893497315166817297979470480362718248777614938 fit (by decide +kernel)
theorem part59 : AtNode par X Y [(2,1),(1,1),(1,0),(2,0),(1,1)] := piece par X Y [(2,1),(1,1),(1,0),(2,0),(1,1)] 3 fit (by decide +kernel)
end
end Riesz10S3.C11.S0
