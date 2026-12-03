import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEC5P3P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 14082, 6504, 25818, 0, 58490, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,100,100,114,0,0,0⟩
def d0 : Nat := 0x8000000000cbd1bb038e000007fffffffc84a503eaad380000800000051a863c7a9b11c00007fffffd97b09d3b2b7a7f80007fffff8f84b22d63604d38000800005ad3ee7171d442e6b0007fffef42142d27df350e5b000800c3b8db5ea225fcbc9367007ecb1941967f09ebcfccb0ce08cd9d0ad9ec4803a003c3045847623a3a36126474050365142acf1881016b2e57c3c8ebbe7b800010e057049d7c42eee0905
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EC5P3P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EC5P3P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (100981 / 2500000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 294544816017150878906250000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![1275139275330615904176389, 222549345492664096680640757371, -280350333734895767464366943934, 63634279610689390937500746840, -5975020947457384745492869920, 236613496913707399396943616, -1264980659805196901830656, 428922428097030649196544, -33198725207447642603520, -11368914700298849648640, 1506320031323174731776, -64228926204211101696, 917920342735847424] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,100,100,114,0,0,0⟩
def d1 : Nat := 0x8000000000cbd1bb038e000007fffffffc84a503eaad380000800000051a863c7a9b11c00007fffffd97b09d3b2b7a7f80007fffff8f84b22d63604d38000800005ad3ee7171d442e6b0007fffef42142d27df350e5b000800c3b8db5ea225fcbc9367007ecb1941967f09ebcfccb0ce08cd9d0ad9ec4803a003c3045847623a3a36126474050365142acf1881016b2e57c3c8ebbe7b800010e057049d7c42eee0905
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EC5P3P2.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EC5P3P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (100981 / 2500000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 294544816017150878906250000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![1275139275330615904176389, 222549345492664096680640757371, -280350333734895767464366943934, 63634279610689390937500746840, -5975020947457384745492869920, 236613496913707399396943616, -1264980659805196901830656, 428922428097030649196544, -33198725207447642603520, -11368914700298849648640, 1506320031323174731776, -64228926204211101696, 917920342735847424] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,100,100,114,0,0,0⟩
def d2 : Nat := 0x8000000000cbd1bb038e000007fffffffc84a503eaad380000800000051a863c7a9b11c00007fffffd97b09d3b2b7a7f80007fffff8f84b22d63604d38000800005ad3ee7171d442e6b0007fffef42142d27df350e5b000800c3b8db5ea225fcbc9367007ecb1941967f09ebcfccb0ce08cd9d0ad9ec4803a003c3045847623a3a36126474050365142acf1881016b2e57c3c8ebbe7b800010e057049d7c42eee0905
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EC5P3P2.cert 2 = ((-43 / 50), (-39 / 50)) ∧
    col2 = (List.range 11).map (combined Cell.EC5P3P2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (100981 / 2500000000) ≤ fixedPrice row col2 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 294544816017150878906250000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![1275139275330615904176389, 222549345492664096680640757371, -280350333734895767464366943934, 63634279610689390937500746840, -5975020947457384745492869920, 236613496913707399396943616, -1264980659805196901830656, 428922428097030649196544, -33198725207447642603520, -11368914700298849648640, 1506320031323174731776, -64228926204211101696, 917920342735847424] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,120,118,132,0,0,0⟩
def d3 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010d7ea34f3313c9ccb701c4800001ff7acfb0456935dd567c23db900001f233610293b7cad1414ac293b00001da4fb44c8faa9172983fdafea00001ee923f87f66b3f0ca62d9e0389000270e69d4bd5650fdb7fab79ebaef002edf549934652fe26d9f5dc4ec45802a4e40cfd52abb4e360c2b2d35c24021d16f0c14ffe7311e1cb3edb71ea8200000012b152af4504515312013cb
def cuts3 : List Nat := [1]

theorem source_3 :
    edgeInterval Cell.EC5P3P2.cert 3 = ((21 / 100), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EC5P3P2.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-30313 / 1000000000) ≤ fixedPrice row col3 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![361568782128812382299886539, 9440118530944212527352466126610088, 53510131457934046661451748014932544, 77221835941301595121694823947191680, 36638416540975594112825106745716480, -5655942387429801312599460008128512, -12230667843864986023461521282433024, -4478129200024213653370948595023872, -168836756498401181348544767262720, 341625092103877687458923222138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,120,118,132,0,0,0⟩
def d4 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010d7ea34f3313c9ccb701c4800001ff7acfb0456935dd567c23db900001f233610293b7cad1414ac293b00001da4fb44c8faa9172983fdafea00001ee923f87f66b3f0ca62d9e0389000270e69d4bd5650fdb7fab79ebaef002edf549934652fe26d9f5dc4ec45802a4e40cfd52abb4e360c2b2d35c24021d16f0c14ffe7311e1cb3edb71ea8200000012b152af4504515312013cb
def cuts4 : List Nat := [1]

theorem source_4 :
    edgeInterval Cell.EC5P3P2.cert 4 = ((21 / 100), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EC5P3P2.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-30313 / 1000000000) ≤ fixedPrice row col4 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![361568782128812382299886539, 9440118530944212527352466126610088, 53510131457934046661451748014932544, 77221835941301595121694823947191680, 36638416540975594112825106745716480, -5655942387429801312599460008128512, -12230667843864986023461521282433024, -4478129200024213653370948595023872, -168836756498401181348544767262720, 341625092103877687458923222138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,128,126,237,8,0,0⟩
def d5 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d4555582054e2959d54277630b94032954b0a981bcab4e797bff725d1c65a48fc5548801fb9c84cafe3edfec88f5b6b714917c02006d2497a20a0c82b498646d8ad300022a4bd9b125224c15635ae6cea3e8b001ccd4ab4a1ef66908e4115ef96f6b50021a97438f13351a93a0593b128415e001fb7f9df5fbb6b72359968cdc6710c001ff5599c65f12c342fc6feb3a7f0d00020034385ba5aedf578334a063ffb8000
def cuts5 : List Nat := [64, 80, 88, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_5 :
    edgeInterval Cell.EC5P3P2.cert 5 = ((-39 / 50), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EC5P3P2.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-394953 / 10000000000) ≤ fixedPrice row col5 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![16946407038802421466481368525144064, -55297739846260018727804879066050560, -373969653173840008699437978257126400, 2209083435816354351807822826464960000, -4250975917643596836486987458047200000, 3513838337819859019188731954738400000, 35418908620455453393868488384000000, -364590519259464562882005755865000000, -5593626831102037651081412880750000000, 440748614374448087017020433359375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,128,126,237,8,0,0⟩
def d6 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d4555582054e2959d54277630b94032954b0a981bcab4e797bff725d1c65a48fc5548801fb9c84cafe3edfec88f5b6b714917c02006d2497a20a0c82b498646d8ad300022a4bd9b125224c15635ae6cea3e8b001ccd4ab4a1ef66908e4115ef96f6b50021a97438f13351a93a0593b128415e001fb7f9df5fbb6b72359968cdc6710c001ff5599c65f12c342fc6feb3a7f0d00020034385ba5aedf578334a063ffb8000
def cuts6 : List Nat := [64, 80, 88, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_6 :
    edgeInterval Cell.EC5P3P2.cert 6 = ((-39 / 50), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EC5P3P2.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-394953 / 10000000000) ≤ fixedPrice row col6 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![16946407038802421466481368525144064, -55297739846260018727804879066050560, -373969653173840008699437978257126400, 2209083435816354351807822826464960000, -4250975917643596836486987458047200000, 3513838337819859019188731954738400000, 35418908620455453393868488384000000, -364590519259464562882005755865000000, -5593626831102037651081412880750000000, 440748614374448087017020433359375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,128,126,237,8,0,0⟩
def d7 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d4555582054e2959d54277630b94032954b0a981bcab4e797bff725d1c65a48fc5548801fb9c84cafe3edfec88f5b6b714917c02006d2497a20a0c82b498646d8ad300022a4bd9b125224c15635ae6cea3e8b001ccd4ab4a1ef66908e4115ef96f6b50021a97438f13351a93a0593b128415e001fb7f9df5fbb6b72359968cdc6710c001ff5599c65f12c342fc6feb3a7f0d00020034385ba5aedf578334a063ffb8000
def cuts7 : List Nat := [64, 80, 88, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_7 :
    edgeInterval Cell.EC5P3P2.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EC5P3P2.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-394953 / 10000000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![16946407038802421466481368525144064, -55297739846260018727804879066050560, -373969653173840008699437978257126400, 2209083435816354351807822826464960000, -4250975917643596836486987458047200000, 3513838337819859019188731954738400000, 35418908620455453393868488384000000, -364590519259464562882005755865000000, -5593626831102037651081412880750000000, 440748614374448087017020433359375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,128,126,237,8,0,0⟩
def d8 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d4555582054e2959d54277630b94032954b0a981bcab4e797bff725d1c65a48fc5548801fb9c84cafe3edfec88f5b6b714917c02006d2497a20a0c82b498646d8ad300022a4bd9b125224c15635ae6cea3e8b001ccd4ab4a1ef66908e4115ef96f6b50021a97438f13351a93a0593b128415e001fb7f9df5fbb6b72359968cdc6710c001ff5599c65f12c342fc6feb3a7f0d00020034385ba5aedf578334a063ffb8000
def cuts8 : List Nat := [64, 80, 88, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_8 :
    edgeInterval Cell.EC5P3P2.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EC5P3P2.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-394953 / 10000000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![16946407038802421466481368525144064, -55297739846260018727804879066050560, -373969653173840008699437978257126400, 2209083435816354351807822826464960000, -4250975917643596836486987458047200000, 3513838337819859019188731954738400000, 35418908620455453393868488384000000, -364590519259464562882005755865000000, -5593626831102037651081412880750000000, 440748614374448087017020433359375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def col9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p9 : PParams := ⟨12,128,126,237,8,0,0⟩
def d9 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d4555582054e2959d54277630b94032954b0a981bcab4e797bff725d1c65a48fc5548801fb9c84cafe3edfec88f5b6b714917c02006d2497a20a0c82b498646d8ad300022a4bd9b125224c15635ae6cea3e8b001ccd4ab4a1ef66908e4115ef96f6b50021a97438f13351a93a0593b128415e001fb7f9df5fbb6b72359968cdc6710c001ff5599c65f12c342fc6feb3a7f0d00020034385ba5aedf578334a063ffb8000
def cuts9 : List Nat := [64, 80, 88, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_9 :
    edgeInterval Cell.EC5P3P2.cert 9 = ((-39 / 50), (57 / 100)) ∧
    col9 = (List.range 11).map (combined Cell.EC5P3P2.cert row 9) ∧
    row.columns.all (fun w => decide ((column Cell.EC5P3P2.cert w 9).length ≤ 11)) = true := by
  decide +kernel

theorem price_9 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-394953 / 10000000000) ≤ fixedPrice row col9 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p9 d9 0 cuts9 = true := by decide +kernel
  have hp := (checkPoly_sound p9 d9 0 cuts9 ok u
    (by norm_num [p9]; exact hl) (by norm_num [p9, cuts9, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p9 d9 i = (![16946407038802421466481368525144064, -55297739846260018727804879066050560, -373969653173840008699437978257126400, 2209083435816354351807822826464960000, -4250975917643596836486987458047200000, 3513838337819859019188731954738400000, 35418908620455453393868488384000000, -364590519259464562882005755865000000, -5593626831102037651081412880750000000, 440748614374448087017020433359375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p9 d9 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col9, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(100981 / 2500000000), (100981 / 2500000000), (100981 / 2500000000), (-30313 / 1000000000), (-30313 / 1000000000), (-394953 / 10000000000), (-394953 / 10000000000), (-394953 / 10000000000), (-394953 / 10000000000), (-394953 / 10000000000)]

theorem balance_positive :
    0 < fixedBalance .EC5P3P2 row bounds ∧ bounds.length = (counts .EC5P3P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEC5P3P2
