import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP3P3P2P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 9475, 3303, 27593, 0, 41294, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,105,119,0,0,0⟩
def d0 : Nat := 0x100000000004c6ea621554000000ffffffffeb1bde17800f500000100000001e9f256adfa26a800000fffffff1793199e8c07d0d00000ffffffd8e7e0896d02527d000010000021af53f62d005ea3820000fffff841acf82d8673bccb200010004c3a74568e73e75e8f442000ff7acacdc761ba4811cde5a5c0106ad8c0eb0d8f7c3c01eac5bd00d5fa08cb8838fe07c6ebc7e9dc16c5f81aac11fd5739da5c32c4c100000294ad88739addb2201d65
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP3P3P2P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-677549 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 1767268896102905273437500000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![3119962997791406040292709, 8586199385269124089566910950476, -3329429103098213387284170413604, 529079200774816667544379481040, -41225816537425004961707219520, 1474470489697292456381661696, -9361262012452301410983936, 2545157187523623895179264, -184617281850765855621120, -68599867066433097891840, 9037920187939048390656, -385373557225266610176, 5507522056415084544] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,108,105,119,0,0,0⟩
def d1 : Nat := 0x100000000004c6ea621554000000ffffffffeb1bde17800f500000100000001e9f256adfa26a800000fffffff1793199e8c07d0d00000ffffffd8e7e0896d02527d000010000021af53f62d005ea3820000fffff841acf82d8673bccb200010004c3a74568e73e75e8f442000ff7acacdc761ba4811cde5a5c0106ad8c0eb0d8f7c3c01eac5bd00d5fa08cb8838fe07c6ebc7e9dc16c5f81aac11fd5739da5c32c4c100000294ad88739addb2201d65
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EP3P3P2P2.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-677549 / 10000000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 1767268896102905273437500000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![3119962997791406040292709, 8586199385269124089566910950476, -3329429103098213387284170413604, 529079200774816667544379481040, -41225816537425004961707219520, 1474470489697292456381661696, -9361262012452301410983936, 2545157187523623895179264, -184617281850765855621120, -68599867066433097891840, 9037920187939048390656, -385373557225266610176, 5507522056415084544] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,124,122,136,0,0,0⟩
def d2 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c00000200975ac62a6c90b74475d5508800001ffb0be57eb3610498454639f0100001f820026340d13cf6731cbf939300001ea8ff0265b8492602ee63b519a00001f75dd192b1a53678c088b54b89100024359d1ddc7f7d570aaa5f151496700287330fd5516aed192adbf99856f1802591c65b32c3872ff8f8a7f007f744020dd16244a922ddb4af85a3239da5e820000002d3ef29de38e9f7942a827a3
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EP3P3P2P2.cert 2 = ((21 / 100), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-115731 / 10000000000) ≤ fixedPrice row col2 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![14002924568001527764448978851, 71746668377496137771552440139490792, 462690385374191914359947412134392896, 701995733233160706882620135524725120, 349705651300457701442643240711448320, -44827803548136862777662660073156608, -111311119684371920188876571541897216, -40889148587261415119370857355214848, -1607512207865693107882182905364480, 3069835714097200191643588999249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,132,129,240,8,0,0⟩
def d3 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts3 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_3 :
    edgeInterval Cell.EP3P3P2P2.cert 3 = ((-39 / 50), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col3 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,132,129,240,8,0,0⟩
def d4 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts4 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_4 :
    edgeInterval Cell.EP3P3P2P2.cert 4 = ((-39 / 50), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col4 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,132,129,240,8,0,0⟩
def d5 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts5 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_5 :
    edgeInterval Cell.EP3P3P2P2.cert 5 = ((-39 / 50), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col5 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,132,129,240,8,0,0⟩
def d6 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts6 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_6 :
    edgeInterval Cell.EP3P3P2P2.cert 6 = ((-39 / 50), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col6 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,132,129,240,8,0,0⟩
def d7 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts7 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_7 :
    edgeInterval Cell.EP3P3P2P2.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,132,129,240,8,0,0⟩
def d8 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa4770001810274acd9bc2a732e9d22369b01c3d2d80db06a1e6ed82073ffd9471f09c6112800fde36b1894037dfbed501a6dfdee35c00ffc937bf3c2bcb95695f0a08aceb40001188a17f3023f9946be489a7532c4d7000de1763e6cef18ac4b5cf22cb2a595f001166ff1d0fbde5a49f7ea7fa07dcf16000f90869edf19220461b1dd25bd5bd2c00100cc657d748880f972326f687fcb20001000000caa55b05798f086178ef7e4000
def cuts8 : List Nat := [64, 80, 84, 85, 86, 88, 96, 128, 160, 176, 180, 184, 192, 256]

theorem source_8 :
    edgeInterval Cell.EP3P3P2P2.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EP3P3P2P2.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EP3P3P2P2.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-184483 / 10000000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![16055263892605698103676726296576, 1061287022096672053096700288405544960, -9260909090780690237694497804314137600, 29824265476687343464777097938184640000, -45072302783866780386142208997424800000, 32618494613876018290416118842645600000, -284445643490128657129558604544000000, -2806860435355847501894301802785000000, -49146998298961970210742481551750000000, 3264268252357466096246445618984375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-677549 / 10000000000), (-677549 / 10000000000), (-115731 / 10000000000), (-184483 / 10000000000), (-184483 / 10000000000), (-184483 / 10000000000), (-184483 / 10000000000), (-184483 / 10000000000), (-184483 / 10000000000)]

theorem balance_positive :
    0 < fixedBalance .EP3P3P2P2 row bounds ∧ bounds.length = (counts .EP3P3P2P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP3P3P2P2
