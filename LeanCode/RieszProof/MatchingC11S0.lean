import RieszProof.MatchingC11S0Hroot
import RieszProof.MatchingC11S0Groot
import RieszProof.MatchingC11S0Chunk00
import RieszProof.MatchingC11S0Chunk01
import RieszProof.MatchingC11S0Chunk02
import RieszProof.MatchingC11S0Chunk03
import RieszProof.MatchingC11S0Chunk04
import RieszProof.MatchingC11S0Chunk05
import RieszProof.MatchingC11S0Chunk06
import RieszProof.MatchingC11S0Chunk07
import RieszProof.MatchingC11S0Chunk08
import RieszProof.MatchingC11S0Chunk09
import RieszProof.MatchingC11S0Chunk10
import RieszProof.MatchingC11S0Chunk11
import RieszProof.MatchingC11S0Chunk12
import RieszProof.MatchingC11S0Chunk13
import RieszProof.MatchingC11S0Chunk14
import RieszProof.MatchingC11S0Chunk15
import RieszProof.MatchingC11S0Chunk16
namespace Riesz10S3.C11.S0
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem good : GoodT par par.A X [Y] := by
  let splitAt := splitNode par X Y fit
  exact (splitAt 1 [] (splitAt 2 [(1,0)] (splitAt 1 [(2,0),(1,0)] (splitAt 2 [(1,0),(2,0),(1,0)] (splitAt 1 [(2,0),(1,0),(2,0),(1,0)] part0 (splitAt 2 [(1,1),(2,0),(1,0),(2,0),(1,0)] part1 (splitAt 0 [(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] (splitAt 0 [(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] (splitAt 1 [(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] part2 (splitAt 0 [(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] (splitAt 2 [(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] part3 (splitAt 0 [(2,1),(0,0),(1,1),(0,0),(0,0),(2,1),(1,1),(2,0),(1,0),(2,0),(1,0)] part4 part5)) part6)) part7) part8))) part9) (splitAt 2 [(1,1),(2,0),(1,0)] part10 part11)) (splitAt 2 [(2,1),(1,0)] (splitAt 2 [(2,0),(2,1),(1,0)] (splitAt 1 [(2,0),(2,0),(2,1),(1,0)] (splitAt 1 [(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 0 [(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 2 [(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] part12 (splitAt 1 [(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] part13 (splitAt 0 [(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 2 [(0,0),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 1 [(2,0),(0,0),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 0 [(1,0),(2,0),(0,0),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 2 [(0,0),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] part14 (splitAt 1 [(2,1),(0,0),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0),(1,0),(1,0),(2,0),(2,0),(2,1),(1,0)] part15 part16)) part17) part18) part19) part20))) part21) (splitAt 0 [(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] (splitAt 2 [(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] part22 (splitAt 1 [(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] part23 (splitAt 0 [(1,1),(2,1),(0,0),(1,1),(1,0),(2,0),(2,0),(2,1),(1,0)] part24 part25))) part26)) part27) (splitAt 1 [(2,1),(2,0),(2,1),(1,0)] (splitAt 1 [(1,0),(2,1),(2,0),(2,1),(1,0)] part28 (splitAt 0 [(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] (splitAt 1 [(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] part29 (splitAt 2 [(1,1),(0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(1,0)] part30 part31)) part32)) part33)) (splitAt 1 [(2,1),(2,1),(1,0)] (splitAt 1 [(1,0),(2,1),(2,1),(1,0)] part34 (splitAt 2 [(1,1),(1,0),(2,1),(2,1),(1,0)] part35 part36)) part37))) (splitAt 2 [(1,1)] (splitAt 1 [(2,0),(1,1)] (splitAt 1 [(1,0),(2,0),(1,1)] (splitAt 2 [(1,0),(1,0),(2,0),(1,1)] (splitAt 2 [(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 0 [(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 1 [(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] part38 (splitAt 2 [(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] part39 (splitAt 0 [(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 1 [(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 2 [(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 0 [(2,0),(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 1 [(0,0),(2,0),(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] part40 (splitAt 2 [(1,1),(0,0),(2,0),(1,0),(0,0),(2,1),(1,1),(0,0),(2,0),(2,0),(1,0),(1,0),(2,0),(1,1)] part41 part42)) part43) part44) part45) part46))) part47) (splitAt 0 [(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] (splitAt 1 [(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] part48 (splitAt 2 [(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] part49 (splitAt 0 [(2,1),(1,1),(0,0),(2,1),(2,0),(1,0),(1,0),(2,0),(1,1)] part50 part51))) part52)) part53) (splitAt 2 [(1,1),(1,0),(2,0),(1,1)] (splitAt 2 [(2,0),(1,1),(1,0),(2,0),(1,1)] part54 (splitAt 0 [(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] (splitAt 2 [(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] part55 (splitAt 1 [(2,1),(0,0),(2,1),(2,0),(1,1),(1,0),(2,0),(1,1)] part56 part57)) part58)) part59)) (splitAt 2 [(1,1),(2,0),(1,1)] (splitAt 2 [(2,0),(1,1),(2,0),(1,1)] part60 (splitAt 1 [(2,1),(2,0),(1,1),(2,0),(1,1)] part61 part62)) part63)) part64))


end
end Riesz10S3.C11.S0
