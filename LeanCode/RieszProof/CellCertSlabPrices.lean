import RieszProof.CellCertSlabs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Riesz10S3.CellCert.Slabs

open CAP.UniPos
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def pJ0 : PParams := ⟨12,124,121,135,0,0,1⟩
private def dJ0 : Nat := 0x10000000000000614f4c000000000000fffffffffffc63e52d60000000000010000000000c21569fdc000000000000fffffffff00802bd1caf400000000010000000036337c08c4020000000000100000005b20396c3978000000000000ffffffbe6e75669b79e7a0000000001000034a22e7bee559780c8000000000fff2ce1139ec55df5ba9280000000010191ba8f6ba15f3ef49eeb97f709600ed7997562d62371da2dc7ca1ce63ca0a9f5ef8e3f3bfe15211bf21ff0b3891685dd00e817bb5b2d63b079b01d2ae
private def cutsJ0 : List Nat := [1]

private def col0 : List Int := [1182841104790514, -582630939929232, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem jensen_source_0 : edgeInterval Cell.S2.cert 0 = ((-9 / 10), (-43 / 50)) ∧
    col0 = (List.range 11).map (combined Cell.S2.cert jensenRow 0) ∧
    jensenWeights.all (fun w => decide ((column Cell.S2.cert w 0).length ≤ 11)) = true := by
  decide +kernel

theorem jensen_price_0 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-857 / 1000000) < jensenPrice ((List.range 11).map (combined Cell.S2.cert jensenRow 0)) u
      ((-9 / 10) + (1 / 25)*u) := by
  rw [← jensen_source_0.2.1]
  have ok : checkPoly pJ0 dJ0 0 cutsJ0 = true := by decide +kernel
  have hp := (checkPoly_sound pJ0 dJ0 0 cutsJ0 ok u
    (by norm_num [pJ0]; exact hl) (by norm_num [pJ0, cutsJ0, lastCut]; exact hr)).2 rfl
  apply jensen_bound (by linarith) (scale := 159252480000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG pJ0 dJ0 i = (![541901621327890416752558890842968750, -446741656785477407366866943093984375, -96187478627003903765714084088093750, 8148027075765498138759870937500000, -267627401703183693643776000000000, 4170057218168075751260160000000, -20292474398401533837312000000, 1762630793203063298457600000, 65525122977713514086400000, -19304983661523700285440000, 916534116773908394803200, -17046724307219581501440, 112190507323565801472] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG pJ0 dJ0 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  have zm : jensenCost = (1437239331 / 50000000000000) := by decide +kernel
  have mm : margin .S2 = (10013889 / 34359738368) := by decide +kernel
  norm_num [Fin.sum_univ_succ, jensenNumerator, denominator, contactProduct, seventhMean, col0, chebSeries, chebAcc, zm, mm]
  ring

private def pJ1 : PParams := ⟨12,144,142,217,5,0,1⟩
private def dJ1 : Nat := 0x201001a61c112eaca65eac29861ec60000001fbdd2188468a817cad0ceec9a11e400000020a5f304e85ad3a0a0d0c2c7530fba3ac0001df3cc91e60b1fa095644f60d6f2d57270002558531c9f6ecb4db16f69ae75a1ab6ab40017499bfe12b72e39fe4be8cc11469ba8940028e7298509fe6d575fd83e2a5aeee8caee801a1dd0ee06f761aed15f28605d8f8ab97740228a207cbff2bf78586121cc5c95a74a42f01f4b9dbf01fce8574320ab18dc3d4bed4e9c201eb29833cb967d1dd992adcce6e842919f1ffd1c36d913a7a0e75fed3e15c462e34e1220001d52586d817ca7239df14043986bbad0
private def cutsJ1 : List Nat := [4, 8, 12, 16, 20, 22, 23, 24, 32]

private def col1 : List Int := [1872831385710867, -4448830608058231, 1535404830785833, -1404715935074553, 164008192143924, -238600773745831, 219160143428067, -2047615764333, 80825187110367, 0, 0]

theorem jensen_source_1 : edgeInterval Cell.S2.cert 1 = ((-9 / 10), (57 / 100)) ∧
    col1 = (List.range 11).map (combined Cell.S2.cert jensenRow 1) ∧
    jensenWeights.all (fun w => decide ((column Cell.S2.cert w 1).length ≤ 11)) = true := by
  decide +kernel

theorem jensen_price_1 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (1239 / 5000000) < jensenPrice ((List.range 11).map (combined Cell.S2.cert jensenRow 1)) u
      ((-9 / 10) + (147 / 100)*u) := by
  rw [← jensen_source_1.2.1]
  have ok : checkPoly pJ1 dJ1 0 cutsJ1 = true := by decide +kernel
  have hp := (checkPoly_sound pJ1 dJ1 0 cutsJ1 ok u
    (by norm_num [pJ1]; exact hl) (by norm_num [pJ1, cutsJ1, lastCut]; exact hr)).2 rfl
  apply jensen_bound (by linarith) (scale := 1274019840000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG pJ1 dJ1 i = (![38975173748151513942365368587681250000, -983343930010379267665875844770607968750, 10445863870533147007871299053287085609375, -61381427848331837369675535876923789062500, 221226721532458283629007625864288093750000, -512527811618784625498057408891589835000000, 775558703338827604122613181717296746000000, -758962611038268549154325703766045334400000, 465616752489487149249901666938325891200000, -178376322573472576133733449917404879360000, 56469618426833073365987315657790889574400, -22519653403893621054655527535707307376640, 5446709589278109809014490480756995915776] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG pJ1 dJ1 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  have zm : jensenCost = (1437239331 / 50000000000000) := by decide +kernel
  have mm : margin .S2 = (10013889 / 34359738368) := by decide +kernel
  norm_num [Fin.sum_univ_succ, jensenNumerator, denominator, contactProduct, seventhMean, col1, chebSeries, chebAcc, zm, mm]
  ring

private def pJ2 : PParams := ⟨12,136,133,196,4,0,1⟩
private def dJ2 : Nat := 0x11001a61c112eaca65eac29861ec6000000bdd2188468a817cad0ceec9a11e40000016ae3738332787da2f00e4766c325c3000096d28c3d9b5c3f540c48a7286d056000015c3c2c93654dbcb7d0f0142bbafb570800d29986b4be6200337c1030cc51a35e0a00dc78cddd12f2ad2839604f1345fa1634814357018d97a3120f556837c757bda21320d8765fdfe837438ae94bad6691f77e7b310ac3abccdaf3cc1d5ff22edf5f7b090e90feb0b1c07484e6296a61f3552172e9ebc1000de72b3c880159cf02fb9920e2bc51c10000233504090c3af5608b7af2c4807e0
private def cutsJ2 : List Nat := [2, 4, 8, 10, 11, 12, 16]

private def col2 : List Int := [-259071740737374, -3747876993842806, 1326482965280662, -875303199470516, -54502816320686, -900259905782, 127495909035226, 86557983164064, 11770276622684, 0, 0]

theorem jensen_source_2 : edgeInterval Cell.S2.cert 2 = ((-9 / 10), (57 / 100)) ∧
    col2 = (List.range 11).map (combined Cell.S2.cert jensenRow 2) ∧
    jensenWeights.all (fun w => decide ((column Cell.S2.cert w 2).length ≤ 11)) = true := by
  decide +kernel

theorem jensen_price_2 (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    (-1099 / 10000000) < jensenPrice ((List.range 11).map (combined Cell.S2.cert jensenRow 2)) u
      ((-9 / 10) + (147 / 100)*u) := by
  rw [← jensen_source_2.2.1]
  have ok : checkPoly pJ2 dJ2 0 cutsJ2 = true := by decide +kernel
  have hp := (checkPoly_sound pJ2 dJ2 0 cutsJ2 ok u
    (by norm_num [pJ2]; exact hl) (by norm_num [pJ2, cutsJ2, lastCut]; exact hr)).2 rfl
  apply jensen_bound (by linarith) (scale := 79626240000000000000000000000000000000) (by norm_num) hp
  have hc (i : Fin 13) : coefZG pJ2 dJ2 i = (![11425354841907074030060115587500000, 1155016341182484611153687386620937500, -27856104161595627888479815861680562500, 228932197881812679712322956503603515625, -840871747734873688107224157090392578125, 1432160592716668613252025980298584531250, -755599309055616318843539759270515875000, -965557347581976513422255034791895900000, 1961622680442220235375888613723493200000, -2236879052713034357833841643275304960000, 2273266588987233801617739184861930598400, -1407478337743351315915970470981706711040, 340419349329881863063405655047312244736] : Fin 13 → Int) i := by
    fin_cases i <;> decide +kernel
  unfold pEvalG
  change ∑ i ∈ Finset.range 13, (coefZG pJ2 dJ2 i : ℝ)*u^i = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  have zm : jensenCost = (1437239331 / 50000000000000) := by decide +kernel
  have mm : margin .S2 = (10013889 / 34359738368) := by decide +kernel
  norm_num [Fin.sum_univ_succ, jensenNumerator, denominator, contactProduct, seventhMean, col2, chebSeries, chebAcc, zm, mm]
  ring

noncomputable def s1_a (y : ℝ) : ℝ :=
  ((7515 : ℝ)*y^1 + (13506 : ℝ)*y^2 + (10167 : ℝ)*y^3 + (-10290 : ℝ)*y^4)/10^6

private def palo : PParams := ⟨4,48,46,52,0,0,1⟩
private def dalo : Nat := 0x13a3debe17ab270f1837ec6825b5af34c37621e319c6f5f0200169934487
private def cutsalo : List Nat := [1]

private theorem sign_alo (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < s1_a (0.005+1.695*u) - 0 := by
  have ok : checkPoly palo dalo 0 cutsalo = true := by decide +kernel
  have hp := (checkPoly_sound palo dalo 0 cutsalo ok u
    (by norm_num [palo]; exact hl) (by norm_num [palo, cutsalo, lastCut]; exact hr)).2 rfl
  have heq : pEvalG palo dalo u = 160000000000000 * (s1_a (0.005+1.695*u) - 0) := by
    have hc (i : Fin 5) : coefZG palo dalo i = (![6066226311, 2074901673456, 6277886690166, 7761412222056, -13589834491989] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG palo dalo i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_a]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

private def pahi : PParams := ⟨4,48,46,52,0,0,1⟩
private def dahi : Nat := 0x2c5c2141e85518f0e7c813981a4a50cb3c8a1e1ce6390a102e8be0bdbb79
private def cutsahi : List Nat := [1]

private theorem sign_ahi (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < (1 / 10) - s1_a (0.005+1.695*u) := by
  have ok : checkPoly pahi dahi 0 cutsahi = true := by decide +kernel
  have hp := (checkPoly_sound pahi dahi 0 cutsahi ok u
    (by norm_num [pahi]; exact hl) (by norm_num [pahi, cutsahi, lastCut]; exact hr)).2 rfl
  have heq : pEvalG pahi dahi u = 160000000000000 * ((1 / 10) - s1_a (0.005+1.695*u)) := by
    have hc (i : Fin 5) : coefZG pahi dahi i = (![15993933773689, -2074901673456, -6277886690166, -7761412222056, 13589834491989] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG pahi dahi i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_a]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

theorem s1_a_bounds (y : ℝ) (hl : 0.005 ≤ y) (hr : y ≤ 1.7) :
    0 < s1_a y ∧ s1_a y < (1 / 10) := by
  let u := (y - 0.005) / 1.695
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hv : u ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 1.695)).mpr (by linarith)
  have hy : 0.005+1.695*u = y := by dsimp [u]; ring
  exact ⟨by simpa only [hy] using sub_pos.mp (sign_alo u hu hv),
    by simpa only [hy] using sub_pos.mp (sign_ahi u hu hv)⟩

noncomputable def s1_e (y : ℝ) : ℝ :=
  ((-30829 : ℝ)*y^1 + (-54058 : ℝ)*y^2 + (-38690 : ℝ)*y^3 + (40370 : ℝ)*y^4)/10^6

private def pelo : PParams := ⟨4,48,48,58,1,0,1⟩
private def delo : Nat := 0xb07d991db01565279741faa46928c94a2ed678430712419495ce247fbfdd
private def cutselo : List Nat := [1, 2]

private theorem sign_elo (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < s1_e (0.005+1.695*u) - (-3 / 20) := by
  have ok : checkPoly pelo delo 0 cutselo = true := by decide +kernel
  have hp := (checkPoly_sound pelo delo 0 cutselo ok u
    (by norm_num [pelo]; exact hl) (by norm_num [pelo, cutselo, lastCut]; exact hr)).2 rfl
  have heq : pEvalG pelo delo u = 160000000000000 * (s1_e (0.005+1.695*u) - (-3 / 20)) := by
    have hc (i : Fin 5) : coefZG pelo delo i = (![23975119798237, -8508211576428, -25113591664938, -29516772541788, 53315997904917] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG pelo delo i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_e]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

private def pehi : PParams := ⟨4,48,48,54,0,0,1⟩
private def dehi : Nat := 0x4f8266e24feb9ad868be055c96d736b5d12a87bcf8edbe6c8005caf9c023
private def cutsehi : List Nat := [1]

private theorem sign_ehi (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < 0 - s1_e (0.005+1.695*u) := by
  have ok : checkPoly pehi dehi 0 cutsehi = true := by decide +kernel
  have hp := (checkPoly_sound pehi dehi 0 cutsehi ok u
    (by norm_num [pehi]; exact hl) (by norm_num [pehi, cutsehi, lastCut]; exact hr)).2 rfl
  have heq : pEvalG pehi dehi u = 160000000000000 * (0 - s1_e (0.005+1.695*u)) := by
    have hc (i : Fin 5) : coefZG pehi dehi i = (![24880201763, 8508211576428, 25113591664938, 29516772541788, -53315997904917] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG pehi dehi i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_e]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

theorem s1_e_bounds (y : ℝ) (hl : 0.005 ≤ y) (hr : y ≤ 1.7) :
    (-3 / 20) < s1_e y ∧ s1_e y < 0 := by
  let u := (y - 0.005) / 1.695
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hv : u ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 1.695)).mpr (by linarith)
  have hy : 0.005+1.695*u = y := by dsimp [u]; ring
  exact ⟨by simpa only [hy] using sub_pos.mp (sign_elo u hu hv),
    by simpa only [hy] using sub_pos.mp (sign_ehi u hu hv)⟩

noncomputable def s1_c (y : ℝ) : ℝ :=
  ((1293 : ℝ)*y^1 + (1583 : ℝ)*y^2 + (1117 : ℝ)*y^3 + (-1227 : ℝ)*y^4)/10^6

private def pclo : PParams := ⟨4,48,46,52,0,0,1⟩
private def dclo : Nat := 0x1143075d128527bdde439a5426afff448be6233a7eedb4a420026c567d9d
private def cutsclo : List Nat := [1]

private theorem sign_clo (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < s1_c (0.005+1.695*u) - 0 := by
  have ok : checkPoly pclo dclo 0 cutsclo = true := by decide +kernel
  have hp := (checkPoly_sound pclo dclo 0 cutsclo ok u
    (by norm_num [pclo]; exact hl) (by norm_num [pclo, cutsclo, lastCut]; exact hr)).2 rfl
  have heq : pEvalG pclo dclo u = 1600000000000000 * (s1_c (0.005+1.695*u) - 0) := by
    have hc (i : Fin 5) : coefZG pclo dclo i = (![10407542173, 3549772493988, 7352971725798, 8512059185748, -16204788067707] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG pclo dclo i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_c]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

private def pchi : PParams := ⟨4,48,46,52,0,0,1⟩
private def dchi : Nat := 0x2ebcf8a2ed7b184221bc65ac195000bb741a1cc581124b5c2e8addfa8263
private def cutschi : List Nat := [1]

private theorem sign_chi (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    0 < (1 / 100) - s1_c (0.005+1.695*u) := by
  have ok : checkPoly pchi dchi 0 cutschi = true := by decide +kernel
  have hp := (checkPoly_sound pchi dchi 0 cutschi ok u
    (by norm_num [pchi]; exact hl) (by norm_num [pchi, cutschi, lastCut]; exact hr)).2 rfl
  have heq : pEvalG pchi dchi u = 1600000000000000 * ((1 / 100) - s1_c (0.005+1.695*u)) := by
    have hc (i : Fin 5) : coefZG pchi dchi i = (![15989592457827, -3549772493988, -7352971725798, -8512059185748, 16204788067707] : Fin 5 → Int) i := by
      fin_cases i <;> decide +kernel
    unfold pEvalG
    change ∑ i ∈ Finset.range 5, (coefZG pchi dchi i : ℝ)*u^i = _
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hc]
    norm_num [Fin.sum_univ_succ, s1_c]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

theorem s1_c_bounds (y : ℝ) (hl : 0.005 ≤ y) (hr : y ≤ 1.7) :
    0 < s1_c y ∧ s1_c y < (1 / 100) := by
  let u := (y - 0.005) / 1.695
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hv : u ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 1.695)).mpr (by linarith)
  have hy : 0.005+1.695*u = y := by dsimp [u]; ring
  exact ⟨by simpa only [hy] using sub_pos.mp (sign_clo u hu hv),
    by simpa only [hy] using sub_pos.mp (sign_chi u hu hv)⟩

end Riesz10S3.CellCert.Slabs
