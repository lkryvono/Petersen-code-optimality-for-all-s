import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedS2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨(197 / 200), (27 / 125), 0, 0, 25853, 0, 24057, 648, 0, [⟨0, 6, 33578⟩, ⟨0, 7, 17580⟩, ⟨1, 5, 12931⟩, ⟨1, 6, 12893⟩, ⟨1, 7, -11857⟩, ⟨1, 8, 27864⟩]⟩

def col0 : List Int := [68958152586480, -1202754417668964, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,140,139,153,0,0,0⟩
def d0 : Nat := 0x4000000000000131ba988555000000000003fffffffffff4a8a3195c07e800000000004000000000261c632e1dfd11000000000003ffffffffcdd37227024aa5e20000000000400000000aa9303ed22c7a0fa0000000000400000011e1a8c9b151d81e1900000000003ffffff3191b7074b994e94f3000000000040000a5599589c55993e42bde40000000003ffd6898a171fb1b0f7f06ce47000000000404f253c147769c88d5496cffe3c7215be43c42f69691ce23ad1d1d5b2e57ad898daa031d139f8902c68cdc1686e9b3a8005ad9db519f378cc1ed72b88a0fee8f960e572c0a2
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.S2.cert 0 = ((-9 / 10), (-43 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.S2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.S2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-358651 / 312500000) ≤ fixedPrice row col0 u ((-9 / 10) + (1 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 30361448448000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![95942974723437462896141531622750488281250, -77218013605022590420805001976548876953125, -20353920976342858950287681157300937500000, 1683237523469923398837615203720039062500, -55113430348765302633548218368000000000, 858545963747213933479754465280000000, -4186914059815043904879722496000000, 362679537140896228327607500800000, 13514286670488564470592307200000, -3975196949397176066160721920000, 188715978578452092829669785600, -3509950366624049465414123520, 23100221791310014763237376] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [1044364762056395, -9448138790734503, 3202750803357364, -2958352112851249, 320893265999469, -481043643964342, 435251054013959, -3246228826562, 148423890998602, 0, 0]
def p1 : PParams := ⟨12,164,161,272,8,0,0⟩
def d1 : Nat := 0x100c92828c163f3389dc36fcccb5486c28a0000000fcc04eee3b2b9acf18c68b27b0efebfbfc000000107ae5af16d9e4993c7df80c916a3a081edb300000e96cdac60459c6c065a3651226f432792ce8400013a046ad99406b7ae9c2efcedc611cf55579528000a15916a7c6d13cbaf3b050045477c0d95751380016117a54dc69c35d19b2cbf9331e5e67985d87c800bf745693f04f940fe3ac23a0c330b4b1b37780e011c1c1555872bb3a355c4b95ca1d739134db230780f819ecfe1dd3ca5709fc97b23683fd9c80b6c6981015e1473c7a76cb38c727212b16f598014ded0fb0ffde4c0abefd248de51b6b8ed87c7ebd9298e06a100015f6f776707fe2dd4d7c63c1f354dd2bda690
def cuts1 : List Nat := [32, 48, 64, 96, 128, 160, 176, 184, 186, 187, 188, 192, 256]

theorem source_1 :
    edgeInterval Cell.S2.cert 1 = ((-9 / 10), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.S2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.S2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-30349 / 10000000000) ≤ fixedPrice row col1 u ((-9 / 10) + (147 / 100)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 971566350336000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![30614342417876260581126410733424597656250000, -751601146327846485517246983544933869433593750, 7807042463062238674511849130071599351435546875, -45093762565779066821154219046158789736640625000, 160478020910304811059374236724862909409546875000, -368489971662994034535861430206271664111032500000, 554299421902397864585592666200357966545122000000, -540367383343876189855122790592453872162540800000, 331219975628919826000192571906564046708230400000, -128879249387482170114578214743176380342097920000, 43851187319803218233130117613442081189702860800, -18547344181020613555961675067101288306552340480, 4485948144696576185472997461384827135204524032] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [1192109810594064, -7964052154450770, 2802564523790152, -1848439846522954, -110357215334910, 3078110496942, 274051270503290, 187972465947760, 26190397232536, 0, 0]
def p2 : PParams := ⟨12,156,156,267,8,0,0⟩
def d2 : Nat := 0x864941460b1f99c4ee1b7e665aa43614500000066027771d95cd678c634593d877f5fdfe000000aa2864914a4d62aec753168e2832006fc6a0000559f46e286e5aa9a4e883584a367ac880850000a6d578e576c2f33b78479ac3a04f3ae444a58006ad9990ab811f20039660d091e3aaa4c1d37a0074574b4b2c63350fb3593f2f4a5a609b6c54b8099b34a516db6109211a154e323b8102d0280e00707626bd60f1b550f3ce66a5730f8f2963422d88450b9b89ea8d11eb8d14166000112c5b6dcc667f757677f1c8d545ea4f09d09c3de8d04ec4337800654245a19d9e2ef74dce65092fa30ee3835a800000beff3c2aebe59238c22dde5bb5457bb10
def cuts2 : List Nat := [32, 64, 96, 112, 128, 160, 176, 184, 185, 186, 188, 192, 256]

theorem source_2 :
    edgeInterval Cell.S2.cert 2 = ((-9 / 10), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.S2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.S2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (21637 / 625000000) ≤ fixedPrice row col2 u ((-9 / 10) + (147 / 100)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 485783175168000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![4062057203891615254872805219378906250000, 8820892071212941125933199907392226660156250, -193092719866713329219780319074469870791015625, 1539762580932829231903946836349964567714843750, -5544311855666322202636403800816607429015625000, 9170192292437176635160107412161103979640000000, -4160072838499397723339529710337374149314000000, -7546575213925060447024164525963264206270400000, 13856389973464243950306760897129679604115200000, -15120913107232470966394103328619440171048960000, 15042400178177721535869730759846040594851430400, -9273672090510306777980837533550644153276170240, 2242974072348288092736498730692413567602262016] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-358651 / 312500000), (-30349 / 10000000000), (21637 / 625000000)]

theorem balance_positive :
    0 < fixedBalance .S2 row bounds ∧ bounds.length = (counts .S2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedS2
