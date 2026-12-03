import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP4P3

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 6101, 1784, 28761, 0, 26273, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,108,122,0,0,0⟩
def d0 : Nat := 0x8000000000131ba9885550000007ffffffffac6f785e003d400000800000007a7c95ab7e89aa000007ffffffc5ada4cbbbe7903400007ffffff6bbf2ed7971777f4000080000085c03e75f483014e080007ffffdd2b630e2c37417aec8000800135d6378da57144cca4628007fdca9b3168d02c4096cdf47b0081dfc06a724fbd5730299251940738bb0fdee01adfec156e32aa78a1abb96b860cac5e4d48e1b4322800001a6f708b9e0f9f8f6ece61
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP4P3.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP4P3.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-791877 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![31958330085410940203748961, 42682807339084678962812863333154, -15787739619629615375905878529416, 2375614978260994397919317924160, -174980898727421561622428878080, 5993115031453875902326646784, -42107514678833359243935744, 10105936285696978780717056, -700105902496925822484480, -275416460973111591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,108,108,122,0,0,0⟩
def d1 : Nat := 0x8000000000131ba9885550000007ffffffffac6f785e003d400000800000007a7c95ab7e89aa000007ffffffc5ada4cbbbe7903400007ffffff6bbf2ed7971777f4000080000085c03e75f483014e080007ffffdd2b630e2c37417aec8000800135d6378da57144cca4628007fdca9b3168d02c4096cdf47b0081dfc06a724fbd5730299251940738bb0fdee01adfec156e32aa78a1abb96b860cac5e4d48e1b4322800001a6f708b9e0f9f8f6ece61
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EP4P3.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EP4P3.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-791877 / 10000000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![31958330085410940203748961, 42682807339084678962812863333154, -15787739619629615375905878529416, 2375614978260994397919317924160, -174980898727421561622428878080, 5993115031453875902326646784, -42107514678833359243935744, 10105936285696978780717056, -700105902496925822484480, -275416460973111591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,108,108,122,0,0,0⟩
def d2 : Nat := 0x8000000000131ba9885550000007ffffffffac6f785e003d400000800000007a7c95ab7e89aa000007ffffffc5ada4cbbbe7903400007ffffff6bbf2ed7971777f4000080000085c03e75f483014e080007ffffdd2b630e2c37417aec8000800135d6378da57144cca4628007fdca9b3168d02c4096cdf47b0081dfc06a724fbd5730299251940738bb0fdee01adfec156e32aa78a1abb96b860cac5e4d48e1b4322800001a6f708b9e0f9f8f6ece61
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EP4P3.cert 2 = ((-43 / 50), (-39 / 50)) ∧
    col2 = (List.range 11).map (combined Cell.EP4P3.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-791877 / 10000000000) ≤ fixedPrice row col2 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![31958330085410940203748961, 42682807339084678962812863333154, -15787739619629615375905878529416, 2375614978260994397919317924160, -174980898727421561622428878080, 5993115031453875902326646784, -42107514678833359243935744, 10105936285696978780717056, -700105902496925822484480, -275416460973111591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,120,118,132,0,0,0⟩
def d3 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010ccc6d2a809d665fa473e4800001ff6e066d68ea5a28302823d3900001f1de37fca4cfefedd7248ddbb00001d99c3548a287bf6131bd1514a00001f1e4c462fb3e0ea01c06e7334900027cb095a17c9bda987d2321a09ef002f22bf59c59c91aeb032b118f2c580299652c104d65fd67637788251824021602dfb859f1f3de070fbd7b910a82000000d2059e70664dc9d1445434b
def cuts3 : List Nat := [1]

theorem source_3 :
    edgeInterval Cell.EP4P3.cert 3 = ((21 / 100), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP4P3.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-111167 / 10000000000) ≤ fixedPrice row col3 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![4062415306180746081449886539, 7143051290074561629309488726610088, 49779589613142322015727274414932544, 78589215166650432811480129547191680, 40464148095156582960656121145716480, -4577781508454539877036349608128512, -12458206250791726324709623682433024, -4586082637975324617970142195023872, -185045160778562854344999167262720, 340742631511242435896017622138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,120,118,132,0,0,0⟩
def d4 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010ccc6d2a809d665fa473e4800001ff6e066d68ea5a28302823d3900001f1de37fca4cfefedd7248ddbb00001d99c3548a287bf6131bd1514a00001f1e4c462fb3e0ea01c06e7334900027cb095a17c9bda987d2321a09ef002f22bf59c59c91aeb032b118f2c580299652c104d65fd67637788251824021602dfb859f1f3de070fbd7b910a82000000d2059e70664dc9d1445434b
def cuts4 : List Nat := [1]

theorem source_4 :
    edgeInterval Cell.EP4P3.cert 4 = ((21 / 100), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EP4P3.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-111167 / 10000000000) ≤ fixedPrice row col4 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![4062415306180746081449886539, 7143051290074561629309488726610088, 49779589613142322015727274414932544, 78589215166650432811480129547191680, 40464148095156582960656121145716480, -4577781508454539877036349608128512, -12458206250791726324709623682433024, -4586082637975324617970142195023872, -185045160778562854344999167262720, 340742631511242435896017622138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,128,126,225,7,0,0⟩
def d5 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts5 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_5 :
    edgeInterval Cell.EP4P3.cert 5 = ((-39 / 50), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EP4P3.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col5 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,128,126,225,7,0,0⟩
def d6 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts6 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_6 :
    edgeInterval Cell.EP4P3.cert 6 = ((-39 / 50), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EP4P3.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col6 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,128,126,225,7,0,0⟩
def d7 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts7 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_7 :
    edgeInterval Cell.EP4P3.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EP4P3.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,128,126,225,7,0,0⟩
def d8 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts8 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_8 :
    edgeInterval Cell.EP4P3.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EP4P3.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def col9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p9 : PParams := ⟨12,128,126,225,7,0,0⟩
def d9 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts9 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_9 :
    edgeInterval Cell.EP4P3.cert 9 = ((-39 / 50), (57 / 100)) ∧
    col9 = (List.range 11).map (combined Cell.EP4P3.cert row 9) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 9).length ≤ 11)) = true := by
  decide +kernel

theorem price_9 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col9 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p9 d9 0 cuts9 = true := by decide +kernel
  have hp := (checkPoly_sound p9 d9 0 cuts9 ok u
    (by norm_num [p9]; exact hl) (by norm_num [p9, cuts9, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p9 d9 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p9 d9 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col9, chebSeries, chebAcc]
  ring

def col10 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p10 : PParams := ⟨12,128,126,225,7,0,0⟩
def d10 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts10 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_10 :
    edgeInterval Cell.EP4P3.cert 10 = ((-39 / 50), (57 / 100)) ∧
    col10 = (List.range 11).map (combined Cell.EP4P3.cert row 10) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 10).length ≤ 11)) = true := by
  decide +kernel

theorem price_10 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col10 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p10 d10 0 cuts10 = true := by decide +kernel
  have hp := (checkPoly_sound p10 d10 0 cuts10 ok u
    (by norm_num [p10]; exact hl) (by norm_num [p10, cuts10, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p10 d10 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p10 d10 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col10, chebSeries, chebAcc]
  ring

def col11 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p11 : PParams := ⟨12,128,126,225,7,0,0⟩
def d11 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts11 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_11 :
    edgeInterval Cell.EP4P3.cert 11 = ((-39 / 50), (57 / 100)) ∧
    col11 = (List.range 11).map (combined Cell.EP4P3.cert row 11) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 11).length ≤ 11)) = true := by
  decide +kernel

theorem price_11 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col11 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p11 d11 0 cuts11 = true := by decide +kernel
  have hp := (checkPoly_sound p11 d11 0 cuts11 ok u
    (by norm_num [p11]; exact hl) (by norm_num [p11, cuts11, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p11 d11 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p11 d11 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col11, chebSeries, chebAcc]
  ring

def col12 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p12 : PParams := ⟨12,128,126,225,7,0,0⟩
def d12 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts12 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_12 :
    edgeInterval Cell.EP4P3.cert 12 = ((-39 / 50), (57 / 100)) ∧
    col12 = (List.range 11).map (combined Cell.EP4P3.cert row 12) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 12).length ≤ 11)) = true := by
  decide +kernel

theorem price_12 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col12 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p12 d12 0 cuts12 = true := by decide +kernel
  have hp := (checkPoly_sound p12 d12 0 cuts12 ok u
    (by norm_num [p12]; exact hl) (by norm_num [p12, cuts12, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p12 d12 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p12 d12 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col12, chebSeries, chebAcc]
  ring

def col13 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p13 : PParams := ⟨12,128,126,225,7,0,0⟩
def d13 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts13 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_13 :
    edgeInterval Cell.EP4P3.cert 13 = ((-39 / 50), (57 / 100)) ∧
    col13 = (List.range 11).map (combined Cell.EP4P3.cert row 13) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 13).length ≤ 11)) = true := by
  decide +kernel

theorem price_13 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col13 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p13 d13 0 cuts13 = true := by decide +kernel
  have hp := (checkPoly_sound p13 d13 0 cuts13 ok u
    (by norm_num [p13]; exact hl) (by norm_num [p13, cuts13, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p13 d13 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p13 d13 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col13, chebSeries, chebAcc]
  ring

def col14 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p14 : PParams := ⟨12,128,126,225,7,0,0⟩
def d14 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203bf60c5506d14871b581c7ed440a181bf520f1e9efbd0761e6da035df5be801fca9dc5ce77c8a0b79c16980e3477c01ff16b456094b5126669ff4e00e8400022c221bb35a8fb511cc2ed4e4dbffb001bf6bece246d6ae11dd03a3c2d7e0b0022dad0c286416c2c8a178d0650a216001f0dd57e3715f07105679ccaaeb55e00201d9655172dd9ca507b33660e115c002000000025393fa01b13bb8c30fd3000
def cuts14 : List Nat := [32, 40, 44, 46, 48, 64, 80, 88, 90, 91, 92, 96, 128]

theorem source_14 :
    edgeInterval Cell.EP4P3.cert 14 = ((-39 / 50), (57 / 100)) ∧
    col14 = (List.range 11).map (combined Cell.EP4P3.cert row 14) ∧
    row.columns.all (fun w => decide ((column Cell.EP4P3.cert w 14).length ≤ 11)) = true := by
  decide +kernel

theorem price_14 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-6699 / 400000000) ≤ fixedPrice row col14 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p14 d14 0 cuts14 = true := by decide +kernel
  have hp := (checkPoly_sound p14 d14 0 cuts14 ok u
    (by norm_num [p14]; exact hl) (by norm_num [p14, cuts14, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p14 d14 i = (![11520154597626383261325144064, 153625711905456837601637886933949440, -1257397983581710075412765733257126400, 3794610859741593815079592726464960000, -5364964961625102020647140083047200000, 3666445733915890846770146954738400000, -75708738416881149546706511616000000, -277184020206370435872255755865000000, -5373359045089230581661803505750000000, 311335964468471012865750902109375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p14 d14 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col14, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-791877 / 10000000000), (-791877 / 10000000000), (-791877 / 10000000000), (-111167 / 10000000000), (-111167 / 10000000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000), (-6699 / 400000000)]

theorem balance_positive :
    0 < fixedBalance .EP4P3 row bounds ∧ bounds.length = (counts .EP4P3).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP4P3
