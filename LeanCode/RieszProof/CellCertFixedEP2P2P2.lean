import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP2P2P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 2249, 0, 30079, 0, 9048, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,107,121,0,0,0⟩
def d0 : Nat := 0x4000000000098dd4c42aa8000003ffffffffd637bc2f001ea00000400000003d3e4ad5bf44d5000003ffffffe2b7b753625b075a00003ffffffba74f8333ac6cd9a0000400000425156845bcd368b040003ffffec68a344e68edf630a400040009dd8d3adb81aa6c458014003fed22a6e7830aba3c6e1047180410ed1166f4dc872f0d231cbaa0389b3dc3c8d25ff6f2d8e66e55054d88b91fc2f5750cc2bd107a764000012c496923fd8a91f35738d
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP2P2P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP2P2P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-935303 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 3534537792205810546875000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![22689026133696705994257293, 26425291879852072430794783619702, -9372487272813402271999881452208, 1341019585493099159713058962080, -93413176404192915014014439040, 3053204633929290309563323392, -23684378493977396421967872, 5010825733569410990358528, -328407946785154111242240, -138282030310325395783680, 18075840375878096781312, -770747114450533220352, 11015044112830169088] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,132,129,240,8,0,0⟩
def d1 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b7312a42b9b50a6a4cfe24380405d80dc4924c701f2b32d89684982f5aa0e800fe6365a281f53eabb4794e993ba5f5c00ff2681d22baacebe0163387452a2e0001192bf59d4dd0457116eee8b6ee2c93000d8d623e74dd19161acce10f1823bcb0011d8b366e904959472f04eb44ed87e6000f5a00c427539fbe5967b3239a4d7280010156d1b9c5ebff83eddb4c27b6dfc800100000d738bb549af5098e7cfae89e000
def cuts1 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_1 :
    edgeInterval Cell.EP2P2P2.cert 1 = ((-39 / 50), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.EP2P2P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75649 / 5000000000) ≤ fixedPrice row col1 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![272825801116517372655987126296576, 1780019267689990526508887876405544960, -13790491802014687949935313894314137600, 39270445150969889716685626138184640000, -52057240093544815402650806247424800000, 33458950312796434065522182592645600000, -1129287632893244237894908604544000000, -2142357204022538634168801802785000000, -47472424243830966007142637801750000000, 2280415507200710725175937806484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,132,129,240,8,0,0⟩
def d2 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b7312a42b9b50a6a4cfe24380405d80dc4924c701f2b32d89684982f5aa0e800fe6365a281f53eabb4794e993ba5f5c00ff2681d22baacebe0163387452a2e0001192bf59d4dd0457116eee8b6ee2c93000d8d623e74dd19161acce10f1823bcb0011d8b366e904959472f04eb44ed87e6000f5a00c427539fbe5967b3239a4d7280010156d1b9c5ebff83eddb4c27b6dfc800100000d738bb549af5098e7cfae89e000
def cuts2 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_2 :
    edgeInterval Cell.EP2P2P2.cert 2 = ((-39 / 50), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.EP2P2P2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75649 / 5000000000) ≤ fixedPrice row col2 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![272825801116517372655987126296576, 1780019267689990526508887876405544960, -13790491802014687949935313894314137600, 39270445150969889716685626138184640000, -52057240093544815402650806247424800000, 33458950312796434065522182592645600000, -1129287632893244237894908604544000000, -2142357204022538634168801802785000000, -47472424243830966007142637801750000000, 2280415507200710725175937806484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,132,129,240,8,0,0⟩
def d3 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b7312a42b9b50a6a4cfe24380405d80dc4924c701f2b32d89684982f5aa0e800fe6365a281f53eabb4794e993ba5f5c00ff2681d22baacebe0163387452a2e0001192bf59d4dd0457116eee8b6ee2c93000d8d623e74dd19161acce10f1823bcb0011d8b366e904959472f04eb44ed87e6000f5a00c427539fbe5967b3239a4d7280010156d1b9c5ebff83eddb4c27b6dfc800100000d738bb549af5098e7cfae89e000
def cuts3 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_3 :
    edgeInterval Cell.EP2P2P2.cert 3 = ((-39 / 50), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP2P2P2.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75649 / 5000000000) ≤ fixedPrice row col3 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![272825801116517372655987126296576, 1780019267689990526508887876405544960, -13790491802014687949935313894314137600, 39270445150969889716685626138184640000, -52057240093544815402650806247424800000, 33458950312796434065522182592645600000, -1129287632893244237894908604544000000, -2142357204022538634168801802785000000, -47472424243830966007142637801750000000, 2280415507200710725175937806484375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-935303 / 10000000000), (-75649 / 5000000000), (-75649 / 5000000000), (-75649 / 5000000000)]

theorem balance_positive :
    0 < fixedBalance .EP2P2P2 row bounds ∧ bounds.length = (counts .EP2P2P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP2P2P2
