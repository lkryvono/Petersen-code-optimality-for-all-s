import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP2P2P2P2P2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 17052, 0, 22368, 11797, 0, [⟨0, 1, -43091⟩]⟩

def col0 : List Int := [-24496828789328, -2016032513165268, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,140,140,154,0,0,0⟩
def d0 : Nat := 0x8000000000131ba988555000000000000007ffffffffac6f785e003d40000000000000800000007a7c95ab7e89aa00000000000007ffffffc6db670dfe2722740000000000007ffffff3f482b697eb96b140000000000008000008b29669b6f46d0a208000000000007fffff2476b3de3bed807308000000000008001466c70107932da89ffda800000000007fd9887f4f72e7011afad3a9f00000000008242389c0c635fced50cec9524e6bbd39507199a54c0510010d00c8248e527f14e930c6b5cbe9c2bf16bf4de562ea55f87b098690a0ec974de8e5dbefd236d938c0fe7c7af6b
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP2P2P2P2P2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP2P2P2P2P2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2P2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-884917 / 2000000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 30361448448000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![179256306647976333997121352208479968276331, -112362416412591172777790256731487561218416, -78400085593809645700019327519593839291636, 12297403443602404566081858706580539521360, -818098516835934750283547105941971271680, 27118210476352481854171009753823576064, -71243608370326297114114321205428224, 45160560719210557272088443749400576, -3908787190412673441853792667566080, -1158996895548922748846637381058560, 155270286524225545916915807944704, -6620667300102818382346803216384, 94618508457205820470220292096] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [-199833066883132, 230063431848866, 1958864694811038, -2256744813215326, -609240097872496, -141733935845566, 89943298595576, 0, 0, 0, 0]
def p1 : PParams := ⟨12,156,153,264,8,0,0⟩
def d1 : Nat := 0x1121987e13b785ad5e2b9a211623bb4fa8000000c1d202a36e457523bf61d47f61a0069300000013b937c03dd3d82d8a96d827d23b8000c00000010201766c113e1c97f786b2f5615b9d2c0000000f22ccb2d08e2e627fdc1a0e1f26c5a25af10000d916059aae18d8a23c0481cdd091069ef6bf0015de8d60bf96eb2c75008bdf61168adfdc72080094ad10b26b7975050ecc1ec25e2a34151d31c01455fc81604fe7b5e805a5a642c79a3901036f40e7ff3a66b73f4bb235c6149d1d2fb338d83931103fb423e21d32aa1602803bc6dd23b00f91b050ffc0a656a3eefd947a3eb7088cf664f72f5f0a10001507bf292ceaee1195ee03525983ef063c8
def cuts1 : List Nat := [16, 32, 64, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_1 :
    edgeInterval Cell.EP2P2P2P2P2.cert 1 = ((-39 / 50), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.EP2P2P2P2P2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP2P2P2P2P2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (229731 / 5000000000) ≤ fixedPrice row col1 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 242891587584000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![114499629842363559935257115394935345931208, -5518584261924450394155263122843218675278070, 88789960588444974220460293153194269379992325, -535285124140655616968771643985658268487239375, 1547095171604461008942451907911859762266912500, -2393404374296619585199954329907314019300200000, 2094252190142672510978867913565972896498000000, -867810685435286026816526390072295735780000000, -308308355016546078006981079294237464000000000, 44728899648442043449867143690977280000000000, 1328591672895202904768612410606878720000000000, -1386652469660301029842905684155596800000000000, 403637458226465201547467754252288000000000000] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-884917 / 2000000000), (229731 / 5000000000)]

theorem balance_positive :
    0 < fixedBalance .EP2P2P2P2P2 row bounds ∧ bounds.length = (counts .EP2P2P2P2P2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP2P2P2P2P2
