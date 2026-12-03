import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP5

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 2376, 0, 29988, 0, 9383, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,105,119,0,0,0⟩
def d0 : Nat := 0x1000000000021f849d5ed0000000fffffffff6b70d5fc723400000100000000d9c10a146f2da000000fffffff97ea2ead82c8ad400000fffffff079c48a54dc8af400001000000ebeeeb99dcd6833c80000fffffbae05a3a46787f4bc800010002317574edc90bbab9d068000ffbcec321599734b5959353900103c3af42731c1bc9b0e056c8400e5a01cd058386c4ead5be2d92814a9af07f4284b8789525db87d610000016d4ecee2bcced225304b
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP5.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP5.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-941971 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 785452842712402343750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![1725117519970482872725579, 5910835460732347593208272488406, -2089607952511165067970098308824, 298245940275976733379668658240, -20759437657659378800647653120, 678762058638854419725182976, -5222833304669901071548416, 1114163425406993731190784, -73311645467711046942720, -30720536193735599063040, 4016853416861799284736, -171277136544562937856, 2447787580628926464] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,108,105,119,0,0,0⟩
def d1 : Nat := 0x1000000000021f849d5ed0000000fffffffff6b70d5fc723400000100000000d9c10a146f2da000000fffffff97ea2ead82c8ad400000fffffff079c48a54dc8af400001000000ebeeeb99dcd6833c80000fffffbae05a3a46787f4bc800010002317574edc90bbab9d068000ffbcec321599734b5959353900103c3af42731c1bc9b0e056c8400e5a01cd058386c4ead5be2d92814a9af07f4284b8789525db87d610000016d4ecee2bcced225304b
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EP5.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EP5.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-941971 / 10000000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 785452842712402343750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![1725117519970482872725579, 5910835460732347593208272488406, -2089607952511165067970098308824, 298245940275976733379668658240, -20759437657659378800647653120, 678762058638854419725182976, -5222833304669901071548416, 1114163425406993731190784, -73311645467711046942720, -30720536193735599063040, 4016853416861799284736, -171277136544562937856, 2447787580628926464] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,120,118,132,0,0,0⟩
def d2 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010c8220502d5661b741a484800001ff68b1bc013e345044733e2b900001f1bab6abe1f524b7ff2d27c3b00001d9515f512cdfc9656bfd8ea2a00001f33d35778d5a0f61b6a68f6e09000281c51c52c97ba9b7a67aeb7ccef002f3a1a18e39081fa3275df6dab458029546a915e82715191439b011662402153ab1f605136ae954c7381816aa8200000030235f901260fba65ef5ecb
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EP5.cert 2 = ((21 / 100), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.EP5.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-96917 / 10000000000) ≤ fixedPrice row col2 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![931127759848901845799886539, 6889294581903559009485760126610088, 48442837308328150133387764014932544, 79062900270008397382246887947191680, 42112760840800713716173842745716480, -4141149755182296577112484008128512, -12553071906686768917176977282433024, -4631090748191435101681732595023872, -191802793144094071730880767262720, 340374714709623865162859222138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,120,118,132,0,0,0⟩
def d3 : Nat := 0x200008b9ccb6f5ae4a935d4d0000002000af89fb70745b5aaddb4780000020054eb16fb69bc9f62d09b7c000002010c8220502d5661b741a484800001ff68b1bc013e345044733e2b900001f1bab6abe1f524b7ff2d27c3b00001d9515f512cdfc9656bfd8ea2a00001f33d35778d5a0f61b6a68f6e09000281c51c52c97ba9b7a67aeb7ccef002f3a1a18e39081fa3275df6dab458029546a915e82715191439b011662402153ab1f605136ae954c7381816aa8200000030235f901260fba65ef5ecb
def cuts3 : List Nat := [1]

theorem source_3 :
    edgeInterval Cell.EP5.cert 3 = ((21 / 100), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP5.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-96917 / 10000000000) ≤ fixedPrice row col3 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![931127759848901845799886539, 6889294581903559009485760126610088, 48442837308328150133387764014932544, 79062900270008397382246887947191680, 42112760840800713716173842745716480, -4141149755182296577112484008128512, -12553071906686768917176977282433024, -4631090748191435101681732595023872, -191802793144094071730880767262720, 340374714709623865162859222138880, 107646758594219823835501427687424, 13907631857773957784121573900288, 691327511800976115688154333184] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,128,126,237,8,0,0⟩
def d4 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts4 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_4 :
    edgeInterval Cell.EP5.cert 4 = ((-39 / 50), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EP5.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col4 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,128,126,237,8,0,0⟩
def d5 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts5 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_5 :
    edgeInterval Cell.EP5.cert 5 = ((-39 / 50), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EP5.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col5 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,128,126,237,8,0,0⟩
def d6 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts6 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_6 :
    edgeInterval Cell.EP5.cert 6 = ((-39 / 50), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EP5.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col6 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,128,126,237,8,0,0⟩
def d7 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts7 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_7 :
    edgeInterval Cell.EP5.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EP5.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,128,126,237,8,0,0⟩
def d8 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts8 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_8 :
    edgeInterval Cell.EP5.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EP5.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def col9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p9 : PParams := ⟨12,128,126,237,8,0,0⟩
def d9 : Nat := 0x2405ac6af0c56984dd0cceae879b7d8d122eab40c32be124636b12c6f94001762d3d3800dbd4c7be5e8a1cff5d455558203191dd88d2bdcb2960b34e3742af981c06d0bab7e98f66351610920d512c801fd1a27c1674300ba2b645d67f1f57c01fe87ef38dc668757568ec16886a900022cc8be53e0697c586f6c8b3e5984b001ba6149272f984b00c28766c4f77a1002349458e276af84fd30b71fdecb0ce001ed781db3eb69e7800cbe1fee54e3a00202678f0fc79c812ce4ac01700efd4002000009be913b9ca05479fad541d9000
def cuts9 : List Nat := [64, 96, 112, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_9 :
    edgeInterval Cell.EP5.cert 9 = ((-39 / 50), (57 / 100)) ∧
    col9 = (List.range 11).map (combined Cell.EP5.cert row 9) ∧
    row.columns.all (fun w => decide ((column Cell.EP5.cert w 9).length ≤ 11)) = true := by
  decide +kernel

theorem price_9 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-150949 / 10000000000) ≤ fixedPrice row col9 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p9 d9 0 cuts9 = true := by decide +kernel
  have hp := (checkPoly_sound p9 d9 0 cuts9 ok u
    (by norm_num [p9]; exact hl) (by norm_num [p9, cuts9, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3217214843750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p9 d9 i = (![12352499043954340488000525144064, 199760262673212393131254410933949440, -1539478365769538660634708303257126400, 4368132406888753165688853826464960000, -5783801449321057613585048708047200000, 3720521968091100815663831954738400000, -122040244674037796440381511616000000, -240742370754061059779505755865000000, -5281524667434553628152506630750000000, 257381047229383731185965745859375000, 17597829936546788013890218875234375000, -18366872862448970872069804988378906250, 5346370514584451272056735280517578125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p9 d9 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col9, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-941971 / 10000000000), (-941971 / 10000000000), (-96917 / 10000000000), (-96917 / 10000000000), (-150949 / 10000000000), (-150949 / 10000000000), (-150949 / 10000000000), (-150949 / 10000000000), (-150949 / 10000000000), (-150949 / 10000000000)]

theorem balance_positive :
    0 < fixedBalance .EP5 row bounds ∧ bounds.length = (counts .EP5).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP5
