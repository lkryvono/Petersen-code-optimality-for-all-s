import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP2P2P2P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 2119, 0, 30172, 0, 8709, []⟩

def col0 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,108,108,122,0,0,0⟩
def d0 : Nat := 0x8000000000131ba9885550000007ffffffffac6f785e003d400000800000007a7c95ab7e89aa000007ffffffc56b0ae12641537400007ffffff758f87934edd6b940000800000848e869bd03f0a72080007ffffd882a987109a642ac0800080013b90868f232d4c54d07a8007fda45c24d6e7a0856365f99f00821d2f1cec650e58463a7e07f4071432d8595b7cfca67085521798a969d5ddc0953b2fb140164ab9a8000017154027747739e02f26fd
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP2P2P2P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP2P2P2P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-929531 / 10000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 7069075584411621093750000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![27905646981925806214686461, 52497746200178844910128810208154, -18682110552920002716275366029416, 2679813542621512739247917924160, -186817550787200773663628878080, 6103906178079754775926646784, -47739997909615106443935744, 10015704207559225180717056, -653761287477610622484480, -276645036923549991567360, 36151680751756193562624, -1541494228901066440704, 22030088225660338176] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p1 : PParams := ⟨12,132,129,240,8,0,0⟩
def d1 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b01a84642e47fb0e65c349fed568580dc553569a63d59d760321dfc13c740800fe682f43c7b7f4a1647f46c4740515c00ff206b91977bf7bdfab79ca2fb6f900011926e4450e70eb6f036a79229c3023000d8d58bd2e8c91609354008e91320870011d82c934d26c92d6eb93b4ae1a1796000f5acca09e3cd3ee30467dfdc8b5e86001015361ca6bf89a09b0d344d64a306c00100000d52ae4435059a76d88534ba7000
def cuts1 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_1 :
    edgeInterval Cell.EP2P2P2P2.cert 1 = ((-39 / 50), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.EP2P2P2P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75891 / 5000000000) ≤ fixedPrice row col1 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![270221967022694826664782326296576, 1762172066279125736848167470405544960, -13724335063671459987113315939314137600, 39226691418689982114505822738184640000, -52060324635636060623360470497424800000, 33432637035849367970829167592645600000, -1160892743518541803868833604544000000, -2117498474934043974193551802785000000, -47409779277166773170885684676750000000, 2243610074658643850876035462734375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p2 : PParams := ⟨12,132,129,240,8,0,0⟩
def d2 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b01a84642e47fb0e65c349fed568580dc553569a63d59d760321dfc13c740800fe682f43c7b7f4a1647f46c4740515c00ff206b91977bf7bdfab79ca2fb6f900011926e4450e70eb6f036a79229c3023000d8d58bd2e8c91609354008e91320870011d82c934d26c92d6eb93b4ae1a1796000f5acca09e3cd3ee30467dfdc8b5e86001015361ca6bf89a09b0d344d64a306c00100000d52ae4435059a76d88534ba7000
def cuts2 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_2 :
    edgeInterval Cell.EP2P2P2P2.cert 2 = ((-39 / 50), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.EP2P2P2P2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75891 / 5000000000) ≤ fixedPrice row col2 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![270221967022694826664782326296576, 1762172066279125736848167470405544960, -13724335063671459987113315939314137600, 39226691418689982114505822738184640000, -52060324635636060623360470497424800000, 33432637035849367970829167592645600000, -1160892743518541803868833604544000000, -2117498474934043974193551802785000000, -47409779277166773170885684676750000000, 2243610074658643850876035462734375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def col3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p3 : PParams := ⟨12,132,129,240,8,0,0⟩
def d3 : Nat := 0x124330fc276f0b5abc5734422c47769f5083a40546dc8aea477ec3a8fec3400d2617726f807ba7b05b152db04fa47700018101b01a84642e47fb0e65c349fed568580dc553569a63d59d760321dfc13c740800fe682f43c7b7f4a1647f46c4740515c00ff206b91977bf7bdfab79ca2fb6f900011926e4450e70eb6f036a79229c3023000d8d58bd2e8c91609354008e91320870011d82c934d26c92d6eb93b4ae1a1796000f5acca09e3cd3ee30467dfdc8b5e86001015361ca6bf89a09b0d344d64a306c00100000d52ae4435059a76d88534ba7000
def cuts3 : List Nat := [64, 96, 128, 160, 176, 180, 182, 183, 184, 192, 256]

theorem source_3 :
    edgeInterval Cell.EP2P2P2P2.cert 3 = ((-39 / 50), (57 / 100)) ∧
    col3 = (List.range 11).map (combined Cell.EP2P2P2P2.cert row 3) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2.cert w 3).length ≤ 11)) = true := by
  decide +kernel

theorem price_3 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-75891 / 5000000000) ≤ fixedPrice row col3 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p3 d3 0 cuts3 = true := by decide +kernel
  have hp := (checkPoly_sound p3 d3 0 cuts3 ok u
    (by norm_num [p3]; exact hl) (by norm_num [p3, cuts3, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 28954933593750000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p3 d3 i = (![270221967022694826664782326296576, 1762172066279125736848167470405544960, -13724335063671459987113315939314137600, 39226691418689982114505822738184640000, -52060324635636060623360470497424800000, 33432637035849367970829167592645600000, -1160892743518541803868833604544000000, -2117498474934043974193551802785000000, -47409779277166773170885684676750000000, 2243610074658643850876035462734375000, 158380469428921092125011969877109375000, -165301855762040737848628244895410156250, 48117334631260061448510617524658203125] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p3 d3 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col3, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-929531 / 10000000000), (-75891 / 5000000000), (-75891 / 5000000000), (-75891 / 5000000000)]

theorem balance_positive :
    0 < fixedBalance .EP2P2P2P2 row bounds ∧ bounds.length = (counts .EP2P2P2P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP2P2P2P2
