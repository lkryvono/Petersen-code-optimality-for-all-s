import RieszProof.MatchingC11E12Hroot
import RieszProof.MatchingC11E12Groot
import RieszProof.MatchingC11E12Chunk00
import RieszProof.MatchingC11E12Chunk01
import RieszProof.MatchingC11E12Chunk02
import RieszProof.MatchingC11E12Chunk03
import RieszProof.MatchingC11E12Chunk04
import RieszProof.MatchingC11E12Chunk05
import RieszProof.MatchingC11E12Chunk06
import RieszProof.MatchingC11E12Chunk07
import RieszProof.MatchingC11E12Chunk08
import RieszProof.MatchingC11E12Chunk09
import RieszProof.MatchingC11E12Chunk10
namespace Riesz10S3.C11.E12
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem good : GoodT par par.A X [Y] := by
  let splitAt := splitNode par X Y fit
  exact (splitAt 0 [] (splitAt 2 [(0,0)] (splitAt 1 [(2,0),(0,0)] (splitAt 2 [(1,0),(2,0),(0,0)] part0 (splitAt 0 [(2,1),(1,0),(2,0),(0,0)] part1 part2)) (splitAt 1 [(1,1),(2,0),(0,0)] (splitAt 2 [(1,0),(1,1),(2,0),(0,0)] (splitAt 1 [(2,0),(1,0),(1,1),(2,0),(0,0)] part3 part4) part5) part6)) (splitAt 1 [(2,1),(0,0)] (splitAt 2 [(1,0),(2,1),(0,0)] (splitAt 0 [(2,0),(1,0),(2,1),(0,0)] (splitAt 1 [(0,0),(2,0),(1,0),(2,1),(0,0)] (splitAt 2 [(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] (splitAt 0 [(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] (splitAt 1 [(0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(2,1),(0,0)] part7 part8) part9) part10) part11) part12) part13) (splitAt 0 [(1,1),(2,1),(0,0)] (splitAt 2 [(0,0),(1,1),(2,1),(0,0)] (splitAt 1 [(2,0),(0,0),(1,1),(2,1),(0,0)] (splitAt 0 [(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] part14 (splitAt 2 [(0,1),(1,0),(2,0),(0,0),(1,1),(2,1),(0,0)] part15 part16)) part17) part18) (splitAt 2 [(0,1),(1,1),(2,1),(0,0)] (splitAt 1 [(2,0),(0,1),(1,1),(2,1),(0,0)] part19 part20) part21)))) (splitAt 1 [(0,1)] (splitAt 2 [(1,0),(0,1)] (splitAt 0 [(2,0),(1,0),(0,1)] (splitAt 2 [(0,0),(2,0),(1,0),(0,1)] (splitAt 0 [(2,0),(0,0),(2,0),(1,0),(0,1)] part22 part23) part24) part25) (splitAt 1 [(2,1),(1,0),(0,1)] (splitAt 2 [(1,0),(2,1),(1,0),(0,1)] (splitAt 0 [(2,0),(1,0),(2,1),(1,0),(0,1)] (splitAt 1 [(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] part26 (splitAt 2 [(1,1),(0,0),(2,0),(1,0),(2,1),(1,0),(0,1)] part27 part28)) part29) part30) (splitAt 2 [(1,1),(2,1),(1,0),(0,1)] (splitAt 0 [(2,0),(1,1),(2,1),(1,0),(0,1)] part31 part32) part33))) (splitAt 2 [(1,1),(0,1)] (splitAt 2 [(2,0),(1,1),(0,1)] (splitAt 0 [(2,0),(2,0),(1,1),(0,1)] (splitAt 1 [(0,0),(2,0),(2,0),(1,1),(0,1)] (splitAt 2 [(1,0),(0,0),(2,0),(2,0),(1,1),(0,1)] part34 part35) part36) part37) (splitAt 0 [(2,1),(2,0),(1,1),(0,1)] part38 part39)) part40)))


end
end Riesz10S3.C11.E12
