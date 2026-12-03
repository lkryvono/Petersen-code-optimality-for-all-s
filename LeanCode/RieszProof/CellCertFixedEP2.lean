import RieszProof.CellCertFixedBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.FixedEP2

open CAP.UniPos

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row : FixedRow := ⟨1, (27 / 125), 0, 0, 27763, 0, 16798, 26061, 0, [⟨0, 4, 47300⟩, ⟨0, 5, -34964⟩, ⟨1, 8, 61371⟩]⟩

def col0 : List Int := [228467550272160, -3465338295733944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def p0 : PParams := ⟨12,140,139,153,0,0,0⟩
def d0 : Nat := 0x4000000000098dd4c42aa800000000000003ffffffffd637bc2f001ea0000000000000400000003d3e4ad5bf44d500000000000003ffffffe3f1284498c0bd7a0000000000003ffffff8c45458bb6ca05aa00000000000040000047f01ebb258018c50400000000000400000255e1f3a44abdc67c4000000000004000a71648044d28cb171815400000000003fec61d2c838ceb3b9817f13e800000000041399c3bc97955b34c7c427aaa1f7435b70373c583a94df9fbd9a764b305eb03b966c434691d077f2d29d4c8c09543022810615505333e6497a041e7ae65ffd3ffbb00e33b99
def cuts0 : List Nat := [1]

theorem source_0 :
    edgeInterval Cell.EP2.cert 0 = ((-43 / 50), (-39 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.EP2.cert row 0) ∧
    row.columns.all (fun w => decide ((column Cell.EP2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-4089493 / 2500000000) ≤ fixedPrice row col0 u ((-43 / 50) + (2 / 25)*u) := by
  have ok : checkPoly p0 d0 0 cuts0 = true := by decide +kernel
  have hp := (checkPoly_sound p0 d0 0 cuts0 ok u
    (by norm_num [p0]; exact hl) (by norm_num [p0, cuts0, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 15180724224000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p0 d0 i = (![104549621085493379314899463538372916755353, -63098699757314025980569909423177077484208, -47717272195889069092556149133207220427068, 6669753177843018779874977126871847885680, -417226111219041943680590589258985635840, 13881047906328280738470373740911788032, 12126500273419933579445111397285888, 23345205626547287637684157874700288, -2347271247440545580316848333783040, -569083429011257015853334690529280, 77635143262112772958457903972352, -3310333650051409191173401608192, 47309254228602910235110146048] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p0 d0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col0, chebSeries, chebAcc]
  ring

def col1 : List Int := [437058677690309, -10911010232896446, 2467912220455751, -4221652220782776, -1278968256947589, -295856336914040, 41533182997297, 0, 0, 0, 0]
def p1 : PParams := ⟨12,156,154,265,8,0,0⟩
def d1 : Nat := 0x224330fc276f0b5abc5734422c47769f5000000183a40546dc8aea477ec3a8fec3400d2600000027726f807ba7b05b152db04fa47700018000000205ab7898b1db7afee03998d7aa5fd1580000001db156bc9da2a70633bac6a7ea8a4dde325fc001d19273fc0c113ce1ee60701ebe9e56a1de0c002796be887ae4e80d9d421e8fb29e742e10523c01776861c3e10bc1fcd6cc833835bc51f00f1700259806adf3ec244073b01b6eeeb2c4dddff4b101dfb77f68a7363463e3d4ce45d152b9e02edcde205e301571efd44db6859d84d55ed3ae85301c11ff887b253760b8e4f616b8576e33fcce216096200035cc9773f50101022e503a4c8044a1e5198
def cuts1 : List Nat := [16, 32, 64, 80, 96, 128, 160, 176, 178, 179, 180, 184, 192, 256]

theorem source_1 :
    edgeInterval Cell.EP2.cert 1 = ((-39 / 50), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.EP2.cert row 1) ∧
    row.columns.all (fun w => decide ((column Cell.EP2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (2043263 / 10000000000) ≤ fixedPrice row col1 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p1 d1 0 cuts1 = true := by decide +kernel
  have hp := (checkPoly_sound p1 d1 0 cuts1 ok u
    (by norm_num [p1]; exact hl) (by norm_num [p1, cuts1, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 485783175168000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p1 d1 i = (![292910629546621041612395289175873394987416, -10411570111706022741347587399297904674774890, 131278670985271056726796010805076059218969025, -719939688257474941445424672784090053576041250, 1995953061943090033125862056661969065549450000, -3046109146704236526688353332701266319850400000, 2707790309476860725157823217479678214871000000, -1035377163084594259041935573544044596560000000, -823261535820196917244257241479881178000000000, 126440963737158126187034383381954560000000000, 2657183345790405809537224821213757440000000000, -2773304939320602059685811368311193600000000000, 807274916452930403094935508504576000000000000] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p1 d1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col1, chebSeries, chebAcc]
  ring

def col2 : List Int := [-1296855180330984, -8736503580175428, 4267413189343890, -2888045384167782, -468229885058142, 129176239725216, 195234734734398, 0, 0, 0, 0]
def p2 : PParams := ⟨12,156,154,265,8,0,0⟩
def d2 : Nat := 0x2121987e13b785ad5e2b9a211623bb4fa8000001c1d202a36e457523bf61d47f61a0069300000023b937c03dd3d82d8a96d827d23b8000c000000202d5bc4c58edbd7f701ccc6bd52fe8ac0000001f7c56282b4d12948779d85a87baf775a70c4001b41733eff76e0b00f4a29874f0fdca3a85dc002a89ef6382504367d4e78a01a5d58f7615bad4014afae20ea40288675960c1e50896e028d3ea3026ccca6212d583322637fc50d86574d8c22b1881dc860c4d6bef63dbdb0227a1a23993a59c90ed205ab8aca6ad7ec809612c86911996b73751f511ffa5dc90f5a8c74e674479ac7f6a27b6e3cf8220001dffd58069debd81ac464a1b7f2028c4028
def cuts2 : List Nat := [8, 16, 32, 64, 80, 96, 128, 160, 176, 180, 181, 182, 184, 192, 256]

theorem source_2 :
    edgeInterval Cell.EP2.cert 2 = ((-39 / 50), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.EP2.cert row 2) ∧
    row.columns.all (fun w => decide ((column Cell.EP2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-607647 / 10000000000) ≤ fixedPrice row col2 u ((-39 / 50) + (27 / 20)*u) := by
  have ok : checkPoly p2 d2 0 cuts2 = true := by decide +kernel
  have hp := (checkPoly_sound p2 d2 0 cuts2 ok u
    (by norm_num [p2]; exact hl) (by norm_num [p2, cuts2, lastCut]; exact hr)).1
  apply fixed_bound (by linarith) (scale := 242891587584000000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG p2 d2 i = (![163332005494392928147971328898849783431208, -7852163214700217131535055176642513128403070, 126447154912437278656554584182950703559679825, -791149594532856661955984182366967206963801875, 2426307918744261388247181758311453282774725000, -4036880631373929220382251499610215679456450000, 3760372718621593552070939196859345943373000000, -1692835379140963651707274482328662923280000000, -183512065047765406750331654187206214000000000, 63220481868579063093517191690977280000000000, 1328591672895202904768612410606878720000000000, -1386652469660301029842905684155596800000000000, 403637458226465201547467754252288000000000000] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG p2 d2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, fixedNumerator, denominator, contactProduct, seventhMean, row, col2, chebSeries, chebAcc]
  ring

def bounds : List Rat := [(-4089493 / 2500000000), (2043263 / 10000000000), (-607647 / 10000000000)]

theorem balance_positive :
    0 < fixedBalance .EP2 row bounds ∧ bounds.length = (counts .EP2).pairCounts.length ∧
    0 < row.a ∧ row.a ≤ 1 ∧ 0 ≤ row.μ0 ∧ 0 ≤ row.μ1 ∧ 0 ≤ row.μ2 ∧
    0 ≤ row.μ3 ∧ 0 ≤ row.μ4 ∧ 0 ≤ row.μ5 ∧ 0 ≤ row.μ6 := by
  decide +kernel

end Riesz10S3.CellCert.FixedEP2
