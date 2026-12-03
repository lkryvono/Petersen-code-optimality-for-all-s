import RieszProof.MatchingC11S1Hroot
import RieszProof.MatchingC11S1Groot
import RieszProof.MatchingC11S1Chunk00
import RieszProof.MatchingC11S1Chunk01
import RieszProof.MatchingC11S1Chunk02
import RieszProof.MatchingC11S1Chunk03
import RieszProof.MatchingC11S1Chunk04
import RieszProof.MatchingC11S1Chunk05
import RieszProof.MatchingC11S1Chunk06
import RieszProof.MatchingC11S1Chunk07
import RieszProof.MatchingC11S1Chunk08
import RieszProof.MatchingC11S1Chunk09
import RieszProof.MatchingC11S1Chunk10
import RieszProof.MatchingC11S1Chunk11
import RieszProof.MatchingC11S1Chunk12
import RieszProof.MatchingC11S1Chunk13
import RieszProof.MatchingC11S1Chunk14
import RieszProof.MatchingC11S1Chunk15
import RieszProof.MatchingC11S1Chunk16
import RieszProof.MatchingC11S1Chunk17
import RieszProof.MatchingC11S1Chunk18
namespace Riesz10S3.C11.S1
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem good : GoodT par par.A X [Y] := by
  let splitAt := splitNode par X Y fit
  exact (splitAt 0 [] (splitAt 1 [(0,0)] (splitAt 2 [(1,0),(0,0)] (splitAt 2 [(2,0),(1,0),(0,0)] (splitAt 2 [(2,0),(2,0),(1,0),(0,0)] (splitAt 2 [(2,0),(2,0),(2,0),(1,0),(0,0)] part0 (splitAt 0 [(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] (splitAt 1 [(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] (splitAt 0 [(1,0),(0,0),(2,1),(2,0),(2,0),(2,0),(1,0),(0,0)] part1 part2) part3) part4)) part5) (splitAt 0 [(2,1),(2,0),(1,0),(0,0)] (splitAt 1 [(0,0),(2,1),(2,0),(1,0),(0,0)] (splitAt 0 [(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] (splitAt 1 [(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] (splitAt 2 [(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] (splitAt 2 [(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] part6 (splitAt 0 [(2,1),(2,0),(1,0),(0,0),(1,0),(0,0),(2,1),(2,0),(1,0),(0,0)] part7 part8)) part9) part10) part11) part12) part13)) (splitAt 0 [(2,1),(1,0),(0,0)] (splitAt 1 [(0,0),(2,1),(1,0),(0,0)] (splitAt 0 [(1,0),(0,0),(2,1),(1,0),(0,0)] (splitAt 1 [(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] part14 (splitAt 1 [(1,1),(0,0),(1,0),(0,0),(2,1),(1,0),(0,0)] part15 part16)) (splitAt 0 [(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] (splitAt 1 [(0,0),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] part17 part18) (splitAt 1 [(0,1),(0,1),(1,0),(0,0),(2,1),(1,0),(0,0)] part19 part20))) (splitAt 0 [(1,1),(0,0),(2,1),(1,0),(0,0)] (splitAt 2 [(0,0),(1,1),(0,0),(2,1),(1,0),(0,0)] part21 part22) part23)) (splitAt 1 [(0,1),(2,1),(1,0),(0,0)] (splitAt 1 [(1,0),(0,1),(2,1),(1,0),(0,0)] (splitAt 2 [(1,0),(1,0),(0,1),(2,1),(1,0),(0,0)] part24 part25) part26) part27))) (splitAt 2 [(1,1),(0,0)] (splitAt 0 [(2,0),(1,1),(0,0)] (splitAt 2 [(0,0),(2,0),(1,1),(0,0)] (splitAt 2 [(2,0),(0,0),(2,0),(1,1),(0,0)] (splitAt 1 [(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] part28 (splitAt 0 [(1,1),(2,0),(2,0),(0,0),(2,0),(1,1),(0,0)] part29 part30)) (splitAt 0 [(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] part31 (splitAt 1 [(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] (splitAt 1 [(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] (splitAt 0 [(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] (splitAt 2 [(0,0),(1,0),(1,0),(0,1),(2,1),(2,0),(0,0),(2,0),(1,1),(0,0)] part32 part33) part34) part35) part36))) part37) (splitAt 2 [(0,1),(2,0),(1,1),(0,0)] part38 part39)) (splitAt 0 [(2,1),(1,1),(0,0)] (splitAt 2 [(0,0),(2,1),(1,1),(0,0)] (splitAt 1 [(2,0),(0,0),(2,1),(1,1),(0,0)] (splitAt 0 [(1,0),(2,0),(0,0),(2,1),(1,1),(0,0)] part40 (splitAt 1 [(0,1),(1,0),(2,0),(0,0),(2,1),(1,1),(0,0)] (splitAt 0 [(1,0),(0,1),(1,0),(2,0),(0,0),(2,1),(1,1),(0,0)] part41 part42) part43)) part44) part45) (splitAt 1 [(0,1),(2,1),(1,1),(0,0)] (splitAt 2 [(1,0),(0,1),(2,1),(1,1),(0,0)] part46 part47) part48)))) (splitAt 1 [(0,1)] (splitAt 2 [(1,0),(0,1)] (splitAt 1 [(2,0),(1,0),(0,1)] (splitAt 2 [(1,0),(2,0),(1,0),(0,1)] (splitAt 2 [(2,0),(1,0),(2,0),(1,0),(0,1)] (splitAt 0 [(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] part49 (splitAt 1 [(0,1),(2,0),(2,0),(1,0),(2,0),(1,0),(0,1)] part50 part51)) (splitAt 1 [(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] part52 (splitAt 0 [(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] (splitAt 0 [(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] (splitAt 1 [(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] (splitAt 2 [(1,0),(0,0),(0,0),(1,1),(2,1),(2,0),(1,0),(2,0),(1,0),(0,1)] part53 part54) part55) part56) part57))) part58) (splitAt 2 [(1,1),(2,0),(1,0),(0,1)] part59 part60)) (splitAt 1 [(2,1),(1,0),(0,1)] (splitAt 2 [(1,0),(2,1),(1,0),(0,1)] (splitAt 0 [(2,0),(1,0),(2,1),(1,0),(0,1)] (splitAt 1 [(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] part61 (splitAt 0 [(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] (splitAt 1 [(0,0),(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] part62 part63) part64)) part65) part66) (splitAt 0 [(1,1),(2,1),(1,0),(0,1)] (splitAt 2 [(0,0),(1,1),(2,1),(1,0),(0,1)] part67 part68) part69))) (splitAt 2 [(1,1),(0,1)] (splitAt 2 [(2,0),(1,1),(0,1)] part70 (splitAt 0 [(2,1),(2,0),(1,1),(0,1)] part71 part72)) part73)))


end
end Riesz10S3.C11.S1
