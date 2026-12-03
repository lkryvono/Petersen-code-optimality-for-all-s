import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP5P3P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 12104, 4446, 26666, 0, 52915, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,107,121,0,0,0⟩
def d0 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc61087dfa52a67f400003ffffff5d2cf1da462fc9d40000400000878629b321779c1a080003ffffe4164cca703f5e5a48800040012d468bf2bd9b399c65a68003fe03a593393ddb66a28223010041844b8a5b325fdd9ff069e824036ecadfa4dea7415af197646108566010e21d6ae391d40ef4f576e400001a7542fcc02e87b5e35527
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP5P3P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP5P3P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-598333 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![31985823886193025356092711, 28364008749876180072439043020654, -11504525386065575133412222279416, 1922744105856179105209817924160, -157327701995033563023428878080, 5827517103144603230326646784, -33744614346808015243935744, 10239909498807250780717056, -768916652649629822484480, -273592317375543591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,108,107,121,0,0,0⟩
def d1 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc61087dfa52a67f400003ffffff5d2cf1da462fc9d40000400000878629b321779c1a080003ffffe4164cca703f5e5a48800040012d468bf2bd9b399c65a68003fe03a593393ddb66a28223010041844b8a5b325fdd9ff069e824036ecadfa4dea7415af197646108566010e21d6ae391d40ef4f576e400001a7542fcc02e87b5e35527
def cuts1 : List Nat := [1]

theorem source_1 :
    edgeInterval Cell.EP5P3P2.cert 1 = ((-43 / 50), (-39 / 50)) ∧
    col1 = (List.range 11).map (combined Cell.EP5P3P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-598333 / 10000000000) ≤ fixedPrice row col1 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![31985823886193025356092711, 28364008749876180072439043020654, -11504525386065575133412222279416, 1922744105856179105209817924160, -157327701995033563023428878080, 5827517103144603230326646784, -33744614346808015243935744, 10239909498807250780717056, -768916652649629822484480, -273592317375543591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,108,107,121,0,0,0⟩
def d2 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc61087dfa52a67f400003ffffff5d2cf1da462fc9d40000400000878629b321779c1a080003ffffe4164cca703f5e5a48800040012d468bf2bd9b399c65a68003fe03a593393ddb66a28223010041844b8a5b325fdd9ff069e824036ecadfa4dea7415af197646108566010e21d6ae391d40ef4f576e400001a7542fcc02e87b5e35527
def cuts2 : List Nat := [1]

theorem source_2 :
    edgeInterval Cell.EP5P3P2.cert 2 = ((-43 / 50), (-39 / 50)) ∧
    col2 = (List.range 11).map (combined Cell.EP5P3P2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-598333 / 10000000000) ≤ fixedPrice row col2 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![31985823886193025356092711, 28364008749876180072439043020654, -11504525386065575133412222279416, 1922744105856179105209817924160, -157327701995033563023428878080, 5827517103144603230326646784, -33744614346808015243935744, 10239909498807250780717056, -768916652649629822484480, -273592317375543591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,108,107,121,0,0,0⟩
def d3 : Nat := 0x4000000000131ba9885550000003ffffffffac6f785e003d400000400000007a7c95ab7e89aa000003ffffffc61087dfa52a67f400003ffffff5d2cf1da462fc9d40000400000878629b321779c1a080003ffffe4164cca703f5e5a48800040012d468bf2bd9b399c65a68003fe03a593393ddb66a28223010041844b8a5b325fdd9ff069e824036ecadfa4dea7415af197646108566010e21d6ae391d40ef4f576e400001a7542fcc02e87b5e35527
def cuts3 : List Nat := [1]

theorem source_3 :
    edgeInterval Cell.EP5P3P2.cert 3 = ((-43 / 50), (-39 / 50)) ∧
    col3 = (List.range 11).map (combined Cell.EP5P3P2.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-598333 / 10000000000) ≤ fixedPrice row col3 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![31985823886193025356092711, 28364008749876180072439043020654, -11504525386065575133412222279416, 1922744105856179105209817924160, -157327701995033563023428878080, 5827517103144603230326646784, -33744614346808015243935744, 10239909498807250780717056, -768916652649629822484480, -273592317375543591567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def col4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p4 : PParams := ⟨12,124,122,136,0,0,0⟩
def d4 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c00000200977a597264d87b15e09b5e8800001ffb3024bd6ae9863982f4f138100001f82f1911a9881dba0ba4fc4b1300001eaafbdb33c9448544b30c7313a00001f6d1ce5f557afc70939154c09d10002411d6d8ced5c0ca2dfe976d7b667002864ff39b4e0d2a1af1ac61617a718025b9141b1fad455736e5b25d993b44020f3850b81d0b833852f569eea413e82000000231095f945d1c94198adf823
def cuts4 : List Nat := [1]

theorem source_4 :
    edgeInterval Cell.EP5P3P2.cert 4 = ((21 / 100), (57 / 100)) ∧
    col4 = (List.range 11).map (combined Cell.EP5P3P2.cert row 4) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 4).length ≤ 11)) = true := by
  decide +kernel

theorem price_4 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-117793 / 10000000000) ≤ fixedPrice row col4 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p4 d4 0 cuts4 = true := by decide +kernel
  have hp := (checkPoly_sound p4 d4 0 cuts4 ok u
    (by norm_num [p4]; exact hl) (by norm_num [p4, cuts4, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p4 d4 i = (![10852026387737156945298978851, 79026663049183071628384137539490792, 475445168431843144856725965734392896, 697389389910381254128091149924725120, 338096165167835234160259906311448320, -47667594472291725615726890473156608, -110666079613359417866989749141897216, -40583115446647715228901583755214848, -1561563612245785245901408505364480, 3072337368437790033230174599249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p4 d4 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col4, chebSeries, chebAcc]
  ring

def col5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p5 : PParams := ⟨12,124,122,136,0,0,0⟩
def d5 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c00000200977a597264d87b15e09b5e8800001ffb3024bd6ae9863982f4f138100001f82f1911a9881dba0ba4fc4b1300001eaafbdb33c9448544b30c7313a00001f6d1ce5f557afc70939154c09d10002411d6d8ced5c0ca2dfe976d7b667002864ff39b4e0d2a1af1ac61617a718025b9141b1fad455736e5b25d993b44020f3850b81d0b833852f569eea413e82000000231095f945d1c94198adf823
def cuts5 : List Nat := [1]

theorem source_5 :
    edgeInterval Cell.EP5P3P2.cert 5 = ((21 / 100), (57 / 100)) ∧
    col5 = (List.range 11).map (combined Cell.EP5P3P2.cert row 5) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 5).length ≤ 11)) = true := by
  decide +kernel

theorem price_5 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-117793 / 10000000000) ≤ fixedPrice row col5 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p5 d5 0 cuts5 = true := by decide +kernel
  have hp := (checkPoly_sound p5 d5 0 cuts5 ok u
    (by norm_num [p5]; exact hl) (by norm_num [p5, cuts5, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p5 d5 i = (![10852026387737156945298978851, 79026663049183071628384137539490792, 475445168431843144856725965734392896, 697389389910381254128091149924725120, 338096165167835234160259906311448320, -47667594472291725615726890473156608, -110666079613359417866989749141897216, -40583115446647715228901583755214848, -1561563612245785245901408505364480, 3072337368437790033230174599249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p5 d5 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col5, chebSeries, chebAcc]
  ring

def col6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p6 : PParams := ⟨12,124,122,136,0,0,0⟩
def d6 : Nat := 0x200004e88326ea3209f2e47b5000000200062bd9d6f41736301cb5838000002002fc43ced6b7a19a7955775c00000200977a597264d87b15e09b5e8800001ffb3024bd6ae9863982f4f138100001f82f1911a9881dba0ba4fc4b1300001eaafbdb33c9448544b30c7313a00001f6d1ce5f557afc70939154c09d10002411d6d8ced5c0ca2dfe976d7b667002864ff39b4e0d2a1af1ac61617a718025b9141b1fad455736e5b25d993b44020f3850b81d0b833852f569eea413e82000000231095f945d1c94198adf823
def cuts6 : List Nat := [1]

theorem source_6 :
    edgeInterval Cell.EP5P3P2.cert 6 = ((21 / 100), (57 / 100)) ∧
    col6 = (List.range 11).map (combined Cell.EP5P3P2.cert row 6) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 6).length ≤ 11)) = true := by
  decide +kernel

theorem price_6 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-117793 / 10000000000) ≤ fixedPrice row col6 u ((21 / 100) + (9 / 25)*u) := by
  have ok : checkPoly p6 d6 0 cuts6 = true := by decide +kernel
  have hp := (checkPoly_sound p6 d6 0 cuts6 ok u
    (by norm_num [p6]; exact hl) (by norm_num [p6, cuts6, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p6 d6 i = (![10852026387737156945298978851, 79026663049183071628384137539490792, 475445168431843144856725965734392896, 697389389910381254128091149924725120, 338096165167835234160259906311448320, -47667594472291725615726890473156608, -110666079613359417866989749141897216, -40583115446647715228901583755214848, -1561563612245785245901408505364480, 3072337368437790033230174599249920, 968820827347978414519512849186816, 125168686719965620057094165102592, 6221947606208785041193388998656] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p6 d6 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col6, chebSeries, chebAcc]
  ring

def col7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p7 : PParams := ⟨12,132,129,216,6,0,0⟩
def d7 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts7 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_7 :
    edgeInterval Cell.EP5P3P2.cert 7 = ((-39 / 50), (57 / 100)) ∧
    col7 = (List.range 11).map (combined Cell.EP5P3P2.cert row 7) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 7).length ≤ 11)) = true := by
  decide +kernel

theorem price_7 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col7 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p7 d7 0 cuts7 = true := by decide +kernel
  have hp := (checkPoly_sound p7 d7 0 cuts7 ok u
    (by norm_num [p7]; exact hl) (by norm_num [p7, cuts7, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p7 d7 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p7 d7 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col7, chebSeries, chebAcc]
  ring

def col8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p8 : PParams := ⟨12,132,129,216,6,0,0⟩
def d8 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts8 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_8 :
    edgeInterval Cell.EP5P3P2.cert 8 = ((-39 / 50), (57 / 100)) ∧
    col8 = (List.range 11).map (combined Cell.EP5P3P2.cert row 8) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 8).length ≤ 11)) = true := by
  decide +kernel

theorem price_8 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col8 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p8 d8 0 cuts8 = true := by decide +kernel
  have hp := (checkPoly_sound p8 d8 0 cuts8 ok u
    (by norm_num [p8]; exact hl) (by norm_num [p8, cuts8, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p8 d8 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p8 d8 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col8, chebSeries, chebAcc]
  ring

def col9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p9 : PParams := ⟨12,132,129,216,6,0,0⟩
def d9 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts9 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_9 :
    edgeInterval Cell.EP5P3P2.cert 9 = ((-39 / 50), (57 / 100)) ∧
    col9 = (List.range 11).map (combined Cell.EP5P3P2.cert row 9) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 9).length ≤ 11)) = true := by
  decide +kernel

theorem price_9 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col9 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p9 d9 0 cuts9 = true := by decide +kernel
  have hp := (checkPoly_sound p9 d9 0 cuts9 ok u
    (by norm_num [p9]; exact hl) (by norm_num [p9, cuts9, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p9 d9 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p9 d9 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col9, chebSeries, chebAcc]
  ring

def col10 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p10 : PParams := ⟨12,132,129,216,6,0,0⟩
def d10 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts10 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_10 :
    edgeInterval Cell.EP5P3P2.cert 10 = ((-39 / 50), (57 / 100)) ∧
    col10 = (List.range 11).map (combined Cell.EP5P3P2.cert row 10) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 10).length ≤ 11)) = true := by
  decide +kernel

theorem price_10 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col10 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p10 d10 0 cuts10 = true := by decide +kernel
  have hp := (checkPoly_sound p10 d10 0 cuts10 ok u
    (by norm_num [p10]; exact hl) (by norm_num [p10, cuts10, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p10 d10 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p10 d10 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col10, chebSeries, chebAcc]
  ring

def col11 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p11 : PParams := ⟨12,132,129,216,6,0,0⟩
def d11 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts11 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_11 :
    edgeInterval Cell.EP5P3P2.cert 11 = ((-39 / 50), (57 / 100)) ∧
    col11 = (List.range 11).map (combined Cell.EP5P3P2.cert row 11) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 11).length ≤ 11)) = true := by
  decide +kernel

theorem price_11 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col11 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p11 d11 0 cuts11 = true := by decide +kernel
  have hp := (checkPoly_sound p11 d11 0 cuts11 ok u
    (by norm_num [p11]; exact hl) (by norm_num [p11, cuts11, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p11 d11 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p11 d11 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col11, chebSeries, chebAcc]
  ring

def col12 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p12 : PParams := ⟨12,132,129,216,6,0,0⟩
def d12 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts12 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_12 :
    edgeInterval Cell.EP5P3P2.cert 12 = ((-39 / 50), (57 / 100)) ∧
    col12 = (List.range 11).map (combined Cell.EP5P3P2.cert row 12) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 12).length ≤ 11)) = true := by
  decide +kernel

theorem price_12 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col12 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p12 d12 0 cuts12 = true := by decide +kernel
  have hp := (checkPoly_sound p12 d12 0 cuts12 ok u
    (by norm_num [p12]; exact hl) (by norm_num [p12, cuts12, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p12 d12 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p12 d12 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col12, chebSeries, chebAcc]
  ring

def col13 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p13 : PParams := ⟨12,132,129,216,6,0,0⟩
def d13 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts13 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_13 :
    edgeInterval Cell.EP5P3P2.cert 13 = ((-39 / 50), (57 / 100)) ∧
    col13 = (List.range 11).map (combined Cell.EP5P3P2.cert row 13) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 13).length ≤ 11)) = true := by
  decide +kernel

theorem price_13 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col13 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p13 d13 0 cuts13 = true := by decide +kernel
  have hp := (checkPoly_sound p13 d13 0 cuts13 ok u
    (by norm_num [p13]; exact hl) (by norm_num [p13, cuts13, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p13 d13 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p13 d13 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col13, chebSeries, chebAcc]
  ring

def col14 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p14 : PParams := ⟨12,132,129,216,6,0,0⟩
def d14 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts14 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_14 :
    edgeInterval Cell.EP5P3P2.cert 14 = ((-39 / 50), (57 / 100)) ∧
    col14 = (List.range 11).map (combined Cell.EP5P3P2.cert row 14) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 14).length ≤ 11)) = true := by
  decide +kernel

theorem price_14 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col14 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p14 d14 0 cuts14 = true := by decide +kernel
  have hp := (checkPoly_sound p14 d14 0 cuts14 ok u
    (by norm_num [p14]; exact hl) (by norm_num [p14, cuts14, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p14 d14 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p14 d14 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col14, chebSeries, chebAcc]
  ring

def col15 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p15 : PParams := ⟨12,132,129,216,6,0,0⟩
def d15 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts15 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_15 :
    edgeInterval Cell.EP5P3P2.cert 15 = ((-39 / 50), (57 / 100)) ∧
    col15 = (List.range 11).map (combined Cell.EP5P3P2.cert row 15) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 15).length ≤ 11)) = true := by
  decide +kernel

theorem price_15 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col15 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p15 d15 0 cuts15 = true := by decide +kernel
  have hp := (checkPoly_sound p15 d15 0 cuts15 ok u
    (by norm_num [p15]; exact hl) (by norm_num [p15, cuts15, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p15 d15 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p15 d15 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col15, chebSeries, chebAcc]
  ring

def col16 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p16 : PParams := ⟨12,132,129,216,6,0,0⟩
def d16 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts16 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_16 :
    edgeInterval Cell.EP5P3P2.cert 16 = ((-39 / 50), (57 / 100)) ∧
    col16 = (List.range 11).map (combined Cell.EP5P3P2.cert row 16) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 16).length ≤ 11)) = true := by
  decide +kernel

theorem price_16 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col16 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p16 d16 0 cuts16 = true := by decide +kernel
  have hp := (checkPoly_sound p16 d16 0 cuts16 ok u
    (by norm_num [p16]; exact hl) (by norm_num [p16, cuts16, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p16 d16 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p16 d16 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col16, chebSeries, chebAcc]
  ring

def col17 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p17 : PParams := ⟨12,132,129,216,6,0,0⟩
def d17 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts17 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_17 :
    edgeInterval Cell.EP5P3P2.cert 17 = ((-39 / 50), (57 / 100)) ∧
    col17 = (List.range 11).map (combined Cell.EP5P3P2.cert row 17) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 17).length ≤ 11)) = true := by
  decide +kernel

theorem price_17 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col17 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p17 d17 0 cuts17 = true := by decide +kernel
  have hp := (checkPoly_sound p17 d17 0 cuts17 ok u
    (by norm_num [p17]; exact hl) (by norm_num [p17, cuts17, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p17 d17 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p17 d17 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col17, chebSeries, chebAcc]
  ring

def col18 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p18 : PParams := ⟨12,132,129,216,6,0,0⟩
def d18 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts18 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_18 :
    edgeInterval Cell.EP5P3P2.cert 18 = ((-39 / 50), (57 / 100)) ∧
    col18 = (List.range 11).map (combined Cell.EP5P3P2.cert row 18) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 18).length ≤ 11)) = true := by
  decide +kernel

theorem price_18 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col18 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p18 d18 0 cuts18 = true := by decide +kernel
  have hp := (checkPoly_sound p18 d18 0 cuts18 ok u
    (by norm_num [p18]; exact hl) (by norm_num [p18, cuts18, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p18 d18 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p18 d18 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col18, chebSeries, chebAcc]
  ring

def col19 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p19 : PParams := ⟨12,132,129,216,6,0,0⟩
def d19 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018102bb54caf2d204d83975a2437dce47580da8e5f2ea8ec81bbda6e555a5fb1ac800fdb3b2552f3d1def1b0415e87973d5c010005e400e0303b2a510554fdc7c9b00011855b740fa71819d617c7fd92f1d8b000dfe90bb159bb4ee7c9806102e2da690011402a1eda252ee3975b1b18565197e000fa290cb0a94280a04cead6b994b4f200100a0de91ddc2ec372e8e0b8034c5240010000000216e0cb1103f340dcd82cd000
def cuts19 : List Nat := [16, 18, 19, 20, 24, 32, 40, 44, 45, 46, 48, 64]

theorem source_19 :
    edgeInterval Cell.EP5P3P2.cert 19 = ((-39 / 50), (57 / 100)) ∧
    col19 = (List.range 11).map (combined Cell.EP5P3P2.cert row 19) ∧
    row.columns.all (fun w => decide ((column Cell.EP5P3P2.cert w 19).length ≤ 11)) = true := by
  decide +kernel

theorem price_19 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-39719 / 2000000000) ≤ fixedPrice row col19 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p19 d19 0 cuts19 = true := by decide +kernel
  have hp := (checkPoly_sound p19 d19 0 cuts19 ok u
    (by norm_num [p19]; exact hl) (by norm_num [p19, cuts19, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p19 d19 i = (![165536753582467257943926296576, 835281749012981935665957722405544960, -7762226418054357790251368549314137600, 26598228804672919404353858038184640000, -42654481535202596152544706372424800000, 32346533960881783628114110092645600000, 30585943065256758546016395456000000, -3054645831754068467454051802785000000, -49771427160227634288271465926750000000, 3631135305760648811042246400234375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p19 d19 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col19, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-598333 / 10000000000), (-598333 / 10000000000), (-598333 / 10000000000), (-598333 / 10000000000), (-117793 / 10000000000), (-117793 / 10000000000), (-117793 / 10000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000), (-39719 / 2000000000)]

theorem balance_positive :
    0 < fixedBalance .EP5P3P2 row bounds ∧ bounds.length = (counts .EP5P3P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP5P3P2
