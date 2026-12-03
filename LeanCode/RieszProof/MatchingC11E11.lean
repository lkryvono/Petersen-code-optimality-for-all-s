import RieszProof.MatchingC11E11Data
namespace Riesz10S3.C11.E11
open CAP.Bernstein N14.Box S3N10
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem hroot : rootIs par H X = true := by decide +kernel
theorem groot : rootIs par G Y = true := by decide +kernel
theorem part0 : AtNode par X Y [(0,0),(2,0),(1,0),(0,0)] := piece par X Y [(0,0),(2,0),(1,0),(0,0)] 60910410606065162 fit (by decide +kernel)
theorem part1 : AtNode par X Y [(0,1),(2,0),(1,0),(0,0)] := piece par X Y [(0,1),(2,0),(1,0),(0,0)] 61727848912492177 fit (by decide +kernel)
theorem part2 : AtNode par X Y [(0,0),(1,0),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(0,0),(1,0),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] 366477957845348131653957172703671696202570438473524800497123088862752636413463553705522674103878913302218710555287785629878325254745568174466238719871053805728731156827541342730 fit (by decide +kernel)
theorem part3 : AtNode par X Y [(0,1),(1,0),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(0,1),(1,0),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] 972777522006770712 fit (by decide +kernel)
theorem part4 : AtNode par X Y [(1,1),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] 211106233845280 fit (by decide +kernel)
theorem part5 : AtNode par X Y [(2,1),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(2,1),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] 4046754481438121268865 fit (by decide +kernel)
theorem part6 : AtNode par X Y [(1,1),(2,0),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(1,1),(2,0),(0,0),(2,1),(1,0),(0,0)] 216 fit (by decide +kernel)
theorem part7 : AtNode par X Y [(2,1),(0,0),(2,1),(1,0),(0,0)] := piece par X Y [(2,1),(0,0),(2,1),(1,0),(0,0)] 56727065 fit (by decide +kernel)
theorem part8 : AtNode par X Y [(0,1),(2,1),(1,0),(0,0)] := piece par X Y [(0,1),(2,1),(1,0),(0,0)] 16163151984344825173642 fit (by decide +kernel)
theorem part9 : AtNode par X Y [(1,0),(1,0),(2,0),(1,1),(0,0)] := piece par X Y [(1,0),(1,0),(2,0),(1,1),(0,0)] 74326726645900795375371442834811556790920 fit (by decide +kernel)
theorem part10 : AtNode par X Y [(1,1),(1,0),(2,0),(1,1),(0,0)] := piece par X Y [(1,1),(1,0),(2,0),(1,1),(0,0)] 15053095776464 fit (by decide +kernel)
theorem part11 : AtNode par X Y [(1,1),(2,0),(1,1),(0,0)] := piece par X Y [(1,1),(2,0),(1,1),(0,0)] 252549281769700828688 fit (by decide +kernel)
theorem part12 : AtNode par X Y [(0,0),(2,1),(1,1),(0,0)] := piece par X Y [(0,0),(2,1),(1,1),(0,0)] 249489125388513748490 fit (by decide +kernel)
theorem part13 : AtNode par X Y [(0,1),(2,1),(1,1),(0,0)] := piece par X Y [(0,1),(2,1),(1,1),(0,0)] 271170233029627042659509773841 fit (by decide +kernel)
theorem part14 : AtNode par X Y [(2,0),(0,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,0),(0,0),(2,0),(1,0),(0,1)] 8403605563346861390006304572672191123345033861292607131236623757714848779325394318396471479068869013388408700281352 fit (by decide +kernel)
theorem part15 : AtNode par X Y [(2,1),(0,0),(2,0),(1,0),(0,1)] := piece par X Y [(2,1),(0,0),(2,0),(1,0),(0,1)] 235470435009 fit (by decide +kernel)
theorem part16 : AtNode par X Y [(0,1),(2,0),(1,0),(0,1)] := piece par X Y [(0,1),(2,0),(1,0),(0,1)] 964438315083345 fit (by decide +kernel)
theorem part17 : AtNode par X Y [(2,0),(2,1),(1,0),(0,1)] := piece par X Y [(2,0),(2,1),(1,0),(0,1)] 249489053379094221849 fit (by decide +kernel)
theorem part18 : AtNode par X Y [(2,1),(2,1),(1,0),(0,1)] := piece par X Y [(2,1),(2,1),(1,0),(0,1)] 15070107899073 fit (by decide +kernel)
theorem part19 : AtNode par X Y [(0,0),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(0,0),(2,0),(2,0),(1,1),(0,1)] 66308180911046604420616401 fit (by decide +kernel)
theorem part20 : AtNode par X Y [(0,1),(2,0),(2,0),(1,1),(0,1)] := piece par X Y [(0,1),(2,0),(2,0),(1,1),(0,1)] 898073 fit (by decide +kernel)
theorem part21 : AtNode par X Y [(1,0),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(1,0),(2,1),(2,0),(1,1),(0,1)] 16113707007932768030928 fit (by decide +kernel)
theorem part22 : AtNode par X Y [(1,1),(2,1),(2,0),(1,1),(0,1)] := piece par X Y [(1,1),(2,1),(2,0),(1,1),(0,1)] 57488080 fit (by decide +kernel)
theorem part23 : AtNode par X Y [(2,1),(1,1),(0,1)] := piece par X Y [(2,1),(1,1),(0,1)] 3 fit (by decide +kernel)

theorem good : GoodT par par.A X [Y] := by
  let splitAt := splitNode par X Y fit
  exact (splitAt 0 [] (splitAt 1 [(0,0)] (splitAt 2 [(1,0),(0,0)] (splitAt 0 [(2,0),(1,0),(0,0)] part0 part1) (splitAt 0 [(2,1),(1,0),(0,0)] (splitAt 2 [(0,0),(2,1),(1,0),(0,0)] (splitAt 1 [(2,0),(0,0),(2,1),(1,0),(0,0)] (splitAt 2 [(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] (splitAt 1 [(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] (splitAt 0 [(1,0),(2,0),(1,0),(2,0),(0,0),(2,1),(1,0),(0,0)] part2 part3) part4) part5) part6) part7) part8)) (splitAt 2 [(1,1),(0,0)] (splitAt 1 [(2,0),(1,1),(0,0)] (splitAt 1 [(1,0),(2,0),(1,1),(0,0)] part9 part10) part11) (splitAt 0 [(2,1),(1,1),(0,0)] part12 part13))) (splitAt 1 [(0,1)] (splitAt 2 [(1,0),(0,1)] (splitAt 0 [(2,0),(1,0),(0,1)] (splitAt 2 [(0,0),(2,0),(1,0),(0,1)] part14 part15) part16) (splitAt 2 [(2,1),(1,0),(0,1)] part17 part18)) (splitAt 2 [(1,1),(0,1)] (splitAt 2 [(2,0),(1,1),(0,1)] (splitAt 0 [(2,0),(2,0),(1,1),(0,1)] part19 part20) (splitAt 1 [(2,1),(2,0),(1,1),(0,1)] part21 part22)) part23)))


end
end Riesz10S3.C11.E11
