import RieszProof.ScalarCertShellApprox
import CAP.UniPos.PolySound

/-! Ten Lean4CAP positivity checks for the shell. -/

namespace Riesz10S3.ScalarShell
open CAP.UniPos Riesz10S3.ScalarCover Riesz10S3

set_option maxHeartbeats 4000000

namespace slope

def form : Form := ⟨(-14716451/22026000), (128764/825975), (-256/1715), (2899328/40472775), (7625/9261), (125/2646)⟩

private theorem logClose : |Real.log ((5/6) : ℝ) - (-182321557/1000000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((6/5) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 248, 245, 275, 0, 6, 1⟩
private def packed : Nat := 0x10000000000867f6e2bf5298a72c9e25894120736a192adf729593af14b21d10000000045029e45c1224562664bd435745a4fbe13bbf7beabb4d3aafee5810000002480ab5df49e2ad541b386b17bbeb1d3ade7c44763baa7fada58000100000eb46e17b0359b949abd0ef943ae675885bf45873a229a19ff40000001000407b04943055e6859076c92c9e942ebe56b457f889fd97bf8000000000100ab4d46a5abd3e44251c7ef6a7fb2ded673cfcf1b28d8bfc00000000000010f07ee01f5e6b73c57a1b35fe134783aabb960220d83540000000000000001542f1853057a940882c368d640e9522e7538e0b0e74210000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (9296261956348594790400000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (1659839679367517030400000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (73892623825509579146792482560000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (1738391882207668509189016181683621056000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (24777547205089685321917868895412709922064039200000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (240260876379773687719966173655801036824285218413364952000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (1774322561395446262284234597139888337692099839057308942330752600 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (13508099453347411880138737409944536822528873807181670897725981 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((5/6) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (1566587796480000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-182321557/1000000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end slope

namespace harmonic

def form : Form := ⟨(-567725/11013), (-219620/33039), (160/3), (-875920/33039), 0, 0⟩

private theorem logClose : |Real.log ((5/6) : ℝ) - (-182321557/1000000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((6/5) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 232, 231, 261, 0, 6, 1⟩
private def packed : Nat := 0x3fffffffffce7a14a1660bb0184a08c6f33a91f5021844497808bc7ce33fffffffe64ae471690f902b864eb356c9aba3865280aa0240966186883ffffff263c6605b1c4af4970ca1beef9725dd6a8f4e8fe9bbe11380003ffffa7509757d14514792deaba0ad020725b61f8b52434904dc0000003ffe75cabc391d04db0df3d174ed47c14bdbd0194d658bed80000000003fcdb956c45ec5db8ead74e07f8c96276035383cdec73400000000000042b0478da492f8fff1195a05f852e53fce8f1ea7364000000000000000592b8d154b15e177af36011818dc95ad5503deab090000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (678585133473177600000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (72484291985172480000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (-5294682860012740042230528000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (-162167792054987129767460657255692800000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (-2280185710076013128279061251285043256524960000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (-21870835372887382021768194115432913488422958801377600000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (-161368289906345261946696522269768374999477218294763519637880 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (-1214303435420884232794659482495730518270774964248375427869 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((5/6) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (380609280000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-182321557/1000000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end harmonic

namespace cost

def form : Form := ⟨(176379/36710), (494177/550650), (-24/5), (655148/275325), 0, 0⟩

private theorem logClose : |Real.log ((5/6) : ℝ) - (-182321557/1000000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((6/5) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 232, 230, 260, 0, 6, 1⟩
private def packed : Nat := 0x2000000002e4d20c8ce6d6f86b1590ff293824bf80bb26552234f2daf320000001803dcef234b6cc9c256c063ebdd5ed81ea1b061a68a1651e08200000cb61adb49dcae3b90368e7a1bb4d858661080de9e748afdb8000200052cb50b32215a3d54ed9cfac251cdc058aa4af9d34a4b71c0000002016fafbae441a318eea42e4a98aaf1bda6b25b06ed26d15800000000022eb58ba093d0c87d93a021546a74f61b0fb1b84e453f40000000000001a1a88469f8512dbed1e1140cb5d82bab694310aca40000000000000002af5c28894290ed27b9bed4164578aadeb4d9a32b70000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (295481004574924800000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (-158965499777587200000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (78704781925140348633457920000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (2420118886875508444493657058835392000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (34059558408540008364161339788186368847874400000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (326821561100176682695904334088320118059848382020664000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (2411922603536450289497617870250571686712281722943692794568200 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (18164865903487109858136715011373478344690420958018875349747 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((5/6) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (63434880000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-182321557/1000000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end cost

namespace atPoint0

def form : Form := ⟨(-317883/18813875), (35872/275325), (-64/245), (246752/1927275), (125/441), 0⟩

private theorem logClose : |Real.log ((5/6) : ℝ) - (-182321557/1000000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((1/11) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((6/5) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 244, 243, 273, 0, 6, 1⟩
private def packed : Nat := 0x40000000003aa6b9f97a848cf61d02f68b3539e2e1f08be33be947b2c8d58400000001e516dc663e47dc16acf83f8b90879f7961b78be0f8762f29e9ff4000001005862182d1ac616f001d6cf07d86a73f6bf038ae0c7a13e3ff00040000688731216ffc194199f00a8a1520fbacefc7ac1aa15f6439d48000004001c4fac7dfb42cc30aa5eaa1e6b16c7657dc8893b3e06ee5e3000000000404407f0d429ef9409b729bd6daca8007948d313a3b74be71800000000000446d69f2c6bdf55ad87cdb0b45bef6df7ea5a02e449fd080000000000000052708bf8036c4ee92501d46c8ee71102b1915e2fcaba28000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (2036251019268418867200000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (488908435790379398400000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (29345802089847418798889297760000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (763269136862444684632694180261163576000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (11008093062193922413623542242881151491698615700000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (105454317965220494401239612301174609042859819945977167000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (779508451881053688651099244079346250837327273370818297356478975 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (5890560346074861552819473698829600278175759824761239154494808 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((5/6) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (382322021760000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-182321557/1000000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint0

namespace atPoint1

def form : Form := ⟨(-10052626933/22484875000), (238073716/1204546875), (-5/16), (26258354/172078125), (1953125/2547216), 0⟩

private theorem logClose : |Real.log ((50/57) : ℝ) - (-65514131/500000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((7/107) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((7/107) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((57/50) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 260, 260, 290, 0, 6, 1⟩
private def packed : Nat := 0x80000000005dead5ceead29647189ec01a4a547b2f446d54a2cf78999ccce73d880000000307d0e8f41211111a61ecb781cc1837e5681fb6fd01678a45a8f71c6180000019a011d7d39896f7a6b052a856836e09a1ff3d4bf1f1093940bcb5f700080000a6da4ccba242d44ce368a0d2ac6cd57f84cf284ed36a2435ef2bbb8000008002d4f31fe5d73be6a929b4529af341357beac8e889a04e176d5673000000000806efd173dbfab2f62838345a5de212991cf55f3509a13c1b717480000000000087b69863a1d38bc727cb3b59723f97ea5d2805e19d3682d48b800000000000000a16b3a5ab8a89f88f226eca2b8bd59d3b76ee8563f8e888bd0000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (241852470180947536912588800000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (55820925718308269100000000000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (3137599128528501625537188052500000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (80054703701576497660623193618111795875000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (1151575249444938980060606642793493143364065042187500000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (11053695576959891690750227064517399035564139665393073234375000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (81702966621794607316467327262640600034875971137795850985087050390625 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (618165544901457944093948032795699862188053420339854278081981084632 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((50/57) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (33662987769600000000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-65514131/500000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint1

namespace atPoint2

def form : Form := ⟨(-21641303011664009/38025178769531250), (250021571908/1183037109375), (-2000/6241), (442884725632/2832119140625), (488281250000/544320803961), 0⟩

private theorem logClose : |Real.log ((250/283) : ℝ) - (-6199299/50000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((33/533) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((33/533) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((283/250) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 288, 288, 318, 0, 6, 1⟩
private def packed : Nat := 0x8000000000a1f2ff5ad3160134ae9e98862d6bb392946f53379bd6dc238ce94edfc5934e8000000053984afea48ad44d85f7c95252f0b04f4bb17878bf28af062b3a0b8653cf7ccf8000002c2d6ea55e85e305673c0c5877ca2829b7a08f9dee40e5a83605caec19a2e39000800011f9218e128634fa5d69e316b64ead524fa07786a5830e2300c233d09585948000008004e1f362225e288e464a5a9a4a646231568262b76a37022b29fb8e701ccc500000000080bfe1518238b293d03cfa50861b7104eeef655756a5909128d47d942b918000000000008d73509eae1ec74527220b73111fab8c8129aa5733eb7a9144b442b8d800000000000000ba5868944c89a5e579e70c3afb4315be89dda4b4761b79073f0e0abb0000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (113345688201226921425656961692262400000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (26129768686258500761983477500000000000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (1456092181209183931818694557904629937500000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (37052007646162916325299564419052814410032303125000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (532774579925027907794181056003398119278376849761743007812500000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (5115401499141767341403612320253488265493162316003192447511853515625000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (37811044780641867509423405025099451720529883869518174695324961557540068359375 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (286139484396585292687295120075997299217175506720173550703285844500803851086 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((250/283) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (15205065842859135890625000000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-6199299/50000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint2

namespace atPoint3

def form : Form := ⟨(-13234628782795289/14501919833984375), (762448388732/3118916015625), (-2000/5929), (1361134308928/8281259765625), (488281250000/388137722049), 0⟩

private theorem logClose : |Real.log ((250/279) : ℝ) - (-6859429/62500000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((29/529) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((29/529) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((279/250) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 292, 291, 321, 0, 6, 1⟩
private def packed : Nat := 0x4000000000436ee6533de57a8de75184af0c111db6939345d77ff867337deff28445887c74000000022ca8b8818ec775d8144c2606f1431c452dcec6aa5c1ab0ffb4b6c9482147e84140000012628d4b74435c5dd88f32d94498d1857ea3eb14a095a690ad77ff9202f9f03700040000779b977ac7de94011c6cd54424fdc2fc77a726a55276970150d9dabf198fa380000040020851c69d68121a1b18b440996c611704b93e0b21c4cf4c21fa9b18ab7aab00000000040504f7c2e9b16123a7ba082ad6483a6de491f639ef5a3b0f7b63e716173e80000000000045ba11982bdb43b5b01b0a2e9f96d63e19636c61e83f1346a9e22f0d8c800000000000000590837e56c398199a75b69089816c35f3d23af6a2aadc3f22f19dd5a40000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (778065402023705119381657077760819200000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (178005382008690973062400132500000000000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (9751042997323934469365657886948716062500000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (246779390632912525631023694433011746459345846875000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (3545506496532310781709502714117787036847999347808618867187500000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (34061342586150545912132928750459159408643728561854276650823490234375000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (251784047533376208665872344364609816997846226227427278146924522858943837890625 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (1906306479878641085332148596904235902827733321290670392348562957638819153863 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((250/279) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (96377986525182721734375000000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-6859429/62500000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint3

namespace atPoint4

def form : Form := ⟨(-82399376410787507/19187714726562500), (801295201676/1828330078125), (-2000/5041), (1467080120704/7635966796875), (488281250000/103857308361), 0⟩

private theorem logClose : |Real.log ((250/267) : ℝ) - (-65787741/1000000000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((17/517) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((17/517) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  have e := Real.log_inv ((267/250) : ℝ)
  norm_num at e
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 288, 287, 317, 0, 6, 1⟩
private def packed : Nat := 0x40000000003623bb63e02ae3e0e5230c8372b937ff550afbbe6db96092f04fb53ad5c643400000001be0dd7bd50a91686c5e9d083fbf8c2c6b63a65493da63a234908e4825c9e6444000000eb9d51018140207b351e474c729bc3904d309f7ddd70698615def3d2f34e2f000400005fa0cd1a93f45c835722315297816d3081cffbd3f26d89c489bed1552be560000004001a12456b7c40f007afb557b66014302d0eeee7a652acd993aff60258d6b3000000000404179a77a703b413d0aba12c030928338b55a14cf23ed6fc90839e4920a00000000000044e87271c2fedcdead5c3f89b143767cb79291b04669b4ef1368722788000000000000005601fd8c75a51cf6953c16632c8932d1be9785c93ae70c6c850677c90000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (42753820065466844980715435354726400000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (9534611701519865073944752500000000000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (496861941832270120460355891831290250000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (12365244849065659626008755555437769741063771875000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (177167694726414275033921902920093743479729250518693593750000000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (1705143575812216163261721276910952199591474504106264871845037109375000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (12609749278710496898320325064605167616301585959269776620175372828733476562500 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (95656354648331232911212690284902782716047156741013159533921197310514415171 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((250/267) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (4137268661106233273437500000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (-65787741/1000000000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint4

namespace atPoint5

def form : Form := ⟨(-13511028077091/39807406250), (-2225754653/688312500), (-1280/2401), (2136044006/8431828125), (8000000000/23532201), 0⟩

private theorem logClose : |Real.log ((100/99) : ℝ) - (314073/31250000)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((1/199) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((1/199) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 272, 270, 300, 0, 6, 1⟩
private def packed : Nat := 0x20000000001b1e060924f198ff3221b075a53de5d855d8bf068202ff468c07a5eb43200000000de152276de00f22526ac9656f9b290fb19c32728359a8c70c9ce6c706002000000751d88a29612c8d73b3394ab539176efc313a452c292389d0a6bb74200000200002f5d3dd4bb0677500205765c7621c51b5476d90199f0d7393c57d0d000000002000cf98e43548149cb4eae41e119a50fb176714473debb2118c8b4ca0000000000020217f73e51b70364d29554646466efa9b6ddc621a3438cbb4b0870000000000000022b4834f531609f6a92452ca07d63bbc47ee917828dac0ad8c6800000000000000002d7d64521736b1ab3d7b1af8bb142b9004c6e0fe97bafae433930000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (399875460462985175079893196800000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (80187518889744447513600000000000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (3878787445253608084523415095040000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (93898895445217662759797659482234775104000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (1338965462635613511451581037794505796759875552800000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (12932808806137655136656358597309043556977518990901303368000000000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (95797342336535167460795344885563106100540962196269617418443053400000000 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (731080411714301989664154560094391513153048021962739196941212550818627 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((100/99) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (23980950660189600000000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (314073/31250000) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint5

namespace atPoint6

def form : Form := ⟨(-5168993/4129875), (-38548/275325), (-16/5), (92992/91775), (2000/441), 0⟩

private theorem logClose : |Real.log ((10/7) : ℝ) - (2786523/7812500)| ≤ 0.00000001 := by
  have hl := CAP.Interval.log_series_lower (t := ((3/17) : ℝ)) (by norm_num) (by norm_num) 12
  have hu := CAP.Interval.log_series_upper (t := ((3/17) : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  apply abs_le.mpr
  constructor <;> linarith

private def params : PParams := ⟨7, 236, 234, 264, 0, 6, 1⟩
private def packed : Nat := 0x20000000001420779fd1336a0f8b39da275b867609c320fad370f825fb52000000008c69cd16b0f69c1615adf36b304abe99573801413078ad78a9200000047be8780c21cbb98b9481c042a10a369039bff03da8c7108f000200001c0f366f7509a80c43a106907ace2a0b7431eef18a6f970f80000020007b19156ed3c37fa2d525701b5d6815dc7a2220b53dc223000000000201556779c35afd326dc4cdec8b6d09f7891c53929f3e22800000000000220c1d007584e0b2b7d270407236c53deeef95a1c3d88000000000000002c8a6f382b6916268872bf633b67596474f56a660aa0000000000000000
private def cuts : List Nat := [7]
private theorem checked : checkPoly params packed 0 cuts = true := by decide +kernel

private theorem c0 : coefZG params packed 0 = (5409571348296908800000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c1 : coefZG params packed 1 = (883129143680697600000000000000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c2 : coefZG params packed 2 = (35954058867098260490036640000000000000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c3 : coefZG params packed 3 = (810233170005521363914184265591864000000000000000000000000000000000 : ℤ) := by decide +kernel
private theorem c4 : coefZG params packed 4 = (11542977668328105152443134045062270635692300000000000000000000000 : ℤ) := by decide +kernel
private theorem c5 : coefZG params packed 5 = (115288572995070386505027981956810321124860798244063000000000000 : ℤ) := by decide +kernel
private theorem c6 : coefZG params packed 6 = (881388479051716746607655483352660582471144624982671038970025 : ℤ) := by decide +kernel
private theorem c7 : coefZG params packed 7 = (7896133134684509518885868223148098064601732133490874539957 : ℤ) := by decide +kernel

theorem positive {z : ℝ} (hl : -0.3 ≤ z) (hu : z ≤ 0.05) :
    0 < form.val z ((2 : ℝ)^z) (((10/7) : ℝ)^z) := by
  have cert := (checkPoly_sound params packed 0 cuts checked (20*z)
    (by norm_num [params]; linarith) (by norm_num [params, cuts, lastCut]; linarith)).2 rfl
  have idn : pEvalG params packed (20*z) = (64756440000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (form.val z (approx (693147181/1000000000) z) (approx (2786523/7812500) z) - radius form) := by
    simp only [pEvalG, show params.n + 1 = 8 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [form, Form.val, approx, radius, Finset.sum_range_succ, Nat.factorial]; ring
  rw [idn] at cert
  have margin := (mul_pos_iff_of_pos_left (by norm_num)).mp cert
  have hz : |z| ≤ 0.3 := abs_le.mpr ⟨hl, by linarith⟩
  have err := form_error form hz (approx_error (b := (2 : ℝ)) (L := (693147181/1000000000)) (by norm_num) hz
    (by norm_num) (abs_le.mpr (by constructor <;> linarith [ScalarCert.log_two_enclosure.1, ScalarCert.log_two_enclosure.2])))
    (approx_error (by norm_num) hz (by norm_num) logClose)
  linarith only [margin, (abs_le.mp err).1]

end atPoint6

end Riesz10S3.ScalarShell
