import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP5P3

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 10164, 3569, 27315, 0, 44163, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,107,121,0,0,0⟩
def d0 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc5f1e5a3199331b400003ffffff61b08470d7db64b4000040000086f98ba7e0b50f86080003ffffe1f1b2830aa535e1c480004001302745b56a65cb425b748003fdf0d9b76ece5073d2a049590041a28e6f1a3704b1e12d5e6b24035cc5998c7be2ea4c0bbcdc0e885a24c26cd65bc8657366e82504e400002580c3b1f4c011c6ac33d7
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP5P3.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP5P3.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-661111 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![45338328173728189024842711, 33140939700851895476172330520654, -12932264476337537260711672279416, 2072590819807471194712217924160, -163144882045739098784228878080, 5883182517654289012726646784, -36335317122695580043935744, 10198406579805548380717056, -747600100454353022484480, -274157410069969191567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,108,107,121,0,0,0⟩
def d1 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc5f1e5a3199331b400003ffffff61b08470d7db64b4000040000086f98ba7e0b50f86080003ffffe1f1b2830aa535e1c480004001302745b56a65cb425b748003fdf0d9b76ece5073d2a049590041a28e6f1a3704b1e12d5e6b24035cc5998c7be2ea4c0bbcdc0e885a24c26cd65bc8657366e82504e400002580c3b1f4c011c6ac33d7
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EP5P3.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EP5P3.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-661111 / 10000000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![45338328173728189024842711, 33140939700851895476172330520654, -12932264476337537260711672279416, 2072590819807471194712217924160, -163144882045739098784228878080, 5883182517654289012726646784, -36335317122695580043935744, 10198406579805548380717056, -747600100454353022484480, -274157410069969191567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,108,107,121,0,0,0⟩
def d2 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc5f1e5a3199331b400003ffffff61b08470d7db64b4000040000086f98ba7e0b50f86080003ffffe1f1b2830aa535e1c480004001302745b56a65cb425b748003fdf0d9b76ece5073d2a049590041a28e6f1a3704b1e12d5e6b24035cc5998c7be2ea4c0bbcdc0e885a24c26cd65bc8657366e82504e400002580c3b1f4c011c6ac33d7
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EP5P3.cert 2 = ((-43 / 50), (-39 / 50)) ∧
    col2 = (List.range 11).map (combined Cell.EP5P3.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-661111 / 10000000000) ≤ fixedPrice row col2 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![45338328173728189024842711, 33140939700851895476172330520654, -12932264476337537260711672279416, 2072590819807471194712217924160, -163144882045739098784228878080, 5883182517654289012726646784, -36335317122695580043935744, 10198406579805548380717056, -747600100454353022484480, -274157410069969191567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,124,122,136,0,0,0⟩
def d3 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c0000020097643e472ffb04c543d59c8800001ffb16c44475e138b9b67ec3c0100001f82488c6811556643264422e9300001ea9979bc959f604713c25161da00001f73637435acb3a68629a1e05111000242a71984ef4a0199fe8be33a396700286cfcfc005a2654db6b3b4e385f18025a201fda6c1605d161c8c7dc4d544020ee02ec4b59cb5e8983f5a787071e820000001c4657d628ea9ed937c328a3
def cuts3 : List Nat := [1]

theorem source_3 :
    edgeInterval Cell.EP5P3.cert 3 = ((21 / 100), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP5P3.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-54809 / 5000000000) ≤ fixedPrice row col3 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![8750619878806270961348978851, 77239121144798760260022463739490792, 467958278046889411171285802534392896, 699982697489196657606288897124725120, 346080776912475361020633999111448320, -45631043214019274290954845673156608, -111117677246678850452647297941897216, -40797371658361082250384386955214848, -1593732585878277373652781305364480, 3070585940533752485021227399249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,124,122,136,0,0,0⟩
def d4 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c0000020097643e472ffb04c543d59c8800001ffb16c44475e138b9b67ec3c0100001f82488c6811556643264422e9300001ea9979bc959f604713c25161da00001f73637435acb3a68629a1e05111000242a71984ef4a0199fe8be33a396700286cfcfc005a2654db6b3b4e385f18025a201fda6c1605d161c8c7dc4d544020ee02ec4b59cb5e8983f5a787071e820000001c4657d628ea9ed937c328a3
def cuts4 : List Nat := [1]

theorem source_4 :
    edgeInterval Cell.EP5P3.cert 4 = ((21 / 100), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EP5P3.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-54809 / 5000000000) ≤ fixedPrice row col4 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![8750619878806270961348978851, 77239121144798760260022463739490792, 467958278046889411171285802534392896, 699982697489196657606288897124725120, 346080776912475361020633999111448320, -45631043214019274290954845673156608, -111117677246678850452647297941897216, -40797371658361082250384386955214848, -1593732585878277373652781305364480, 3070585940533752485021227399249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,124,122,136,0,0,0⟩
def d5 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c0000020097643e472ffb04c543d59c8800001ffb16c44475e138b9b67ec3c0100001f82488c6811556643264422e9300001ea9979bc959f604713c25161da00001f73637435acb3a68629a1e05111000242a71984ef4a0199fe8be33a396700286cfcfc005a2654db6b3b4e385f18025a201fda6c1605d161c8c7dc4d544020ee02ec4b59cb5e8983f5a787071e820000001c4657d628ea9ed937c328a3
def cuts5 : List Nat := [1]

theorem source_5 :
    edgeInterval Cell.EP5P3.cert 5 = ((21 / 100), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EP5P3.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-54809 / 5000000000) ≤ fixedPrice row col5 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![8750619878806270961348978851, 77239121144798760260022463739490792, 467958278046889411171285802534392896, 699982697489196657606288897124725120, 346080776912475361020633999111448320, -45631043214019274290954845673156608, -111117677246678850452647297941897216, -40797371658361082250384386955214848, -1593732585878277373652781305364480, 3070585940533752485021227399249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,132,129,240,8,0,0⟩
def d6 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts6 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_6 :
    edgeInterval Cell.EP5P3.cert 6 = ((-39 / 50), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EP5P3.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col6 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,132,129,240,8,0,0⟩
def d7 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts7 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_7 :
    edgeInterval Cell.EP5P3.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EP5P3.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,132,129,240,8,0,0⟩
def d8 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts8 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_8 :
    edgeInterval Cell.EP5P3.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EP5P3.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def col9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p9 : PParams := ⟨12,132,129,240,8,0,0⟩
def d9 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts9 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_9 :
    edgeInterval Cell.EP5P3.cert 9 = ((-39 / 50), (57 / 100)) ∧
    col9 = (List.range 11).map (combined Cell.EP5P3.cert row 9) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 9).length ≤ 11)) = true := by
  decide +kernel

theorem price_9 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col9 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p9 d9 0 cuts9 = true := by decide +kernel
  have hp := (checkPoly_sound p9 d9 0 cuts9 ok u
    (by norm_num [p9]; exact hl) (by norm_num [p9, cuts9, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p9 d9 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p9 d9 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col9, chebSeries, chebAcc]
  ring

def col10 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p10 : PParams := ⟨12,132,129,240,8,0,0⟩
def d10 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts10 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_10 :
    edgeInterval Cell.EP5P3.cert 10 = ((-39 / 50), (57 / 100)) ∧
    col10 = (List.range 11).map (combined Cell.EP5P3.cert row 10) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 10).length ≤ 11)) = true := by
  decide +kernel

theorem price_10 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col10 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p10 d10 0 cuts10 = true := by decide +kernel
  have hp := (checkPoly_sound p10 d10 0 cuts10 ok u
    (by norm_num [p10]; exact hl) (by norm_num [p10, cuts10, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p10 d10 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p10 d10 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col10, chebSeries, chebAcc]
  ring

def col11 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p11 : PParams := ⟨12,132,129,240,8,0,0⟩
def d11 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts11 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_11 :
    edgeInterval Cell.EP5P3.cert 11 = ((-39 / 50), (57 / 100)) ∧
    col11 = (List.range 11).map (combined Cell.EP5P3.cert row 11) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 11).length ≤ 11)) = true := by
  decide +kernel

theorem price_11 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col11 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p11 d11 0 cuts11 = true := by decide +kernel
  have hp := (checkPoly_sound p11 d11 0 cuts11 ok u
    (by norm_num [p11]; exact hl) (by norm_num [p11, cuts11, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p11 d11 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p11 d11 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col11, chebSeries, chebAcc]
  ring

def col12 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p12 : PParams := ⟨12,132,129,240,8,0,0⟩
def d12 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts12 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_12 :
    edgeInterval Cell.EP5P3.cert 12 = ((-39 / 50), (57 / 100)) ∧
    col12 = (List.range 11).map (combined Cell.EP5P3.cert row 12) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 12).length ≤ 11)) = true := by
  decide +kernel

theorem price_12 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col12 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p12 d12 0 cuts12 = true := by decide +kernel
  have hp := (checkPoly_sound p12 d12 0 cuts12 ok u
    (by norm_num [p12]; exact hl) (by norm_num [p12, cuts12, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p12 d12 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p12 d12 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col12, chebSeries, chebAcc]
  ring

def col13 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p13 : PParams := ⟨12,132,129,240,8,0,0⟩
def d13 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts13 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_13 :
    edgeInterval Cell.EP5P3.cert 13 = ((-39 / 50), (57 / 100)) ∧
    col13 = (List.range 11).map (combined Cell.EP5P3.cert row 13) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 13).length ≤ 11)) = true := by
  decide +kernel

theorem price_13 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col13 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p13 d13 0 cuts13 = true := by decide +kernel
  have hp := (checkPoly_sound p13 d13 0 cuts13 ok u
    (by norm_num [p13]; exact hl) (by norm_num [p13, cuts13, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p13 d13 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p13 d13 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col13, chebSeries, chebAcc]
  ring

def col14 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p14 : PParams := ⟨12,132,129,240,8,0,0⟩
def d14 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts14 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_14 :
    edgeInterval Cell.EP5P3.cert 14 = ((-39 / 50), (57 / 100)) ∧
    col14 = (List.range 11).map (combined Cell.EP5P3.cert row 14) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 14).length ≤ 11)) = true := by
  decide +kernel

theorem price_14 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col14 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p14 d14 0 cuts14 = true := by decide +kernel
  have hp := (checkPoly_sound p14 d14 0 cuts14 ok u
    (by norm_num [p14]; exact hl) (by norm_num [p14, cuts14, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p14 d14 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p14 d14 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col14, chebSeries, chebAcc]
  ring

def col15 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p15 : PParams := ⟨12,132,129,240,8,0,0⟩
def d15 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts15 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_15 :
    edgeInterval Cell.EP5P3.cert 15 = ((-39 / 50), (57 / 100)) ∧
    col15 = (List.range 11).map (combined Cell.EP5P3.cert row 15) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 15).length ≤ 11)) = true := by
  decide +kernel

theorem price_15 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col15 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p15 d15 0 cuts15 = true := by decide +kernel
  have hp := (checkPoly_sound p15 d15 0 cuts15 ok u
    (by norm_num [p15]; exact hl) (by norm_num [p15, cuts15, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p15 d15 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p15 d15 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col15, chebSeries, chebAcc]
  ring

def col16 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p16 : PParams := ⟨12,132,129,240,8,0,0⟩
def d16 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts16 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_16 :
    edgeInterval Cell.EP5P3.cert 16 = ((-39 / 50), (57 / 100)) ∧
    col16 = (List.range 11).map (combined Cell.EP5P3.cert row 16) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 16).length ≤ 11)) = true := by
  decide +kernel

theorem price_16 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col16 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p16 d16 0 cuts16 = true := by decide +kernel
  have hp := (checkPoly_sound p16 d16 0 cuts16 ok u
    (by norm_num [p16]; exact hl) (by norm_num [p16, cuts16, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p16 d16 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p16 d16 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col16, chebSeries, chebAcc]
  ring

def col17 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p17 : PParams := ⟨12,132,129,240,8,0,0⟩
def d17 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts17 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_17 :
    edgeInterval Cell.EP5P3.cert 17 = ((-39 / 50), (57 / 100)) ∧
    col17 = (List.range 11).map (combined Cell.EP5P3.cert row 17) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 17).length ≤ 11)) = true := by
  decide +kernel

theorem price_17 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col17 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p17 d17 0 cuts17 = true := by decide +kernel
  have hp := (checkPoly_sound p17 d17 0 cuts17 ok u
    (by norm_num [p17]; exact hl) (by norm_num [p17, cuts17, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p17 d17 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p17 d17 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col17, chebSeries, chebAcc]
  ring

def col18 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p18 : PParams := ⟨12,132,129,240,8,0,0⟩
def d18 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts18 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_18 :
    edgeInterval Cell.EP5P3.cert 18 = ((-39 / 50), (57 / 100)) ∧
    col18 = (List.range 11).map (combined Cell.EP5P3.cert row 18) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 18).length ≤ 11)) = true := by
  decide +kernel

theorem price_18 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col18 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p18 d18 0 cuts18 = true := by decide +kernel
  have hp := (checkPoly_sound p18 d18 0 cuts18 ok u
    (by norm_num [p18]; exact hl) (by norm_num [p18, cuts18, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p18 d18 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p18 d18 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col18, chebSeries, chebAcc]
  ring

def col19 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p19 : PParams := ⟨12,132,129,240,8,0,0⟩
def d19 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810289dd482ede7f6207f0f18a6d626fd80dae291350d69124c8ecb0491923056800fdd51b6289aceff43738c0fa8f3a75c00ffdb69bf96c853c709b299bf4379a000118814c18b82cb6736fe98ebd79754f000de843ceb61fa4592b27c82f323a22100115e460c37891e8d54a417abfe622fe000f9443bfd33c8541d0e40833555c57200100c3f513ae41d58289682cadaa052400100000c08749d80beadc442124654d000
def cuts19 : List Nat := [64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_19 :
    edgeInterval Cell.EP5P3.cert 19 = ((-39 / 50), (57 / 100)) ∧
    col19 = (List.range 11).map (combined Cell.EP5P3.cert row 19) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3.cert w 19).length ≤ 11)) = true := by
  decide +kernel

theorem price_19 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-187699 / 10000000000) ≤ fixedPrice row col19 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p19 d19 0 cuts19 = true := by decide +kernel
  have hp := (checkPoly_sound p19 d19 0 cuts19 ok u
    (by norm_num [p19]; exact hl) (by norm_num [p19, cuts19, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p19 d19 i = (![244058831214407427699697526296576, 1017468637032253977067514714405544960, -8950303061196393394575523109314137600, 29099594193357409818128166838184640000, -44507133077843526522471262872424800000, 32572821615194047726398246342645600000, -189970151513432707229008604544000000, -2881169324459089603755801802785000000, -49334259597162460624499825301750000000, 3374288792644504709745078431484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p19 d19 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col19, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-661111 / 10000000000), (-661111 / 10000000000), (-661111 / 10000000000), (-54809 / 5000000000), (-54809 / 5000000000), (-54809 / 5000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000), (-187699 / 10000000000)]

theorem balance_positive :
    0 < fixedBalance .EP5P3 row bounds ∧ bounds.length = (counts .EP5P3).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP5P3
