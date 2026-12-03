import RieszProof.CellCertCensusPrices
import RieszProof.CellCertFixedEC5P3P2
import RieszProof.CellCertFixedEP2
import RieszProof.CellCertFixedEP2P2
import RieszProof.CellCertFixedEP2P2P2
import RieszProof.CellCertFixedEP2P2P2P2
import RieszProof.CellCertFixedEP2P2P2P2P2
import RieszProof.CellCertFixedEP3P2P2
import RieszProof.CellCertFixedEP3P3P2P2
import RieszProof.CellCertFixedEP4P3
import RieszProof.CellCertFixedEP5
import RieszProof.CellCertFixedEP5P2P2
import RieszProof.CellCertFixedEP5P3
import RieszProof.CellCertFixedEP5P3P2
import RieszProof.CellCertFixedS2
import RieszProof.CellCertFixedEP5P2

namespace Riesz10S3.CellCert

noncomputable section

def FixedTypeBound (c : Cell) (r : FixedRow) (prices : List Rat) (tau : Nat) : Prop :=
  let interval := edgeInterval c.cert tau
  let coeffs := (List.range 11).map (combined c.cert r tau)
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    ((prices[tau]?.getD 0 : Rat) : ℝ) ≤ fixedPrice r coeffs u
      (interval.1 + ((interval.2 : ℝ) - interval.1)*u)

def FixedCertificate (c : Cell) (r : FixedRow) (prices : List Rat) : Prop :=
  r.target = (if c = .EP5P2 then 14 / 100 else 216 / 1000) ∧
  0 < fixedBalance c r prices ∧ prices.length = (counts c).pairCounts.length ∧
  (0 < r.a ∧ r.a ≤ 1 ∧ 0 ≤ r.μ0 ∧ 0 ≤ r.μ1 ∧ 0 ≤ r.μ2 ∧ 0 ≤ r.μ3 ∧
    0 ≤ r.μ4 ∧ 0 ≤ r.μ5 ∧ 0 ≤ r.μ6) ∧
  ∀ tau : Fin ((counts c).pairCounts.length), FixedTypeBound c r prices tau

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem FixedEC5P3P2.certificate : FixedCertificate .EC5P3P2 FixedEC5P3P2.row FixedEC5P3P2.bounds := by
  refine ⟨by decide +kernel, FixedEC5P3P2.balance_positive.1,
    FixedEC5P3P2.balance_positive.2.1, FixedEC5P3P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 10, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_0.1, ← FixedEC5P3P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_0 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_1.1, ← FixedEC5P3P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_1 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_2.1, ← FixedEC5P3P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_2 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_3.1, ← FixedEC5P3P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_3 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_4.1, ← FixedEC5P3P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_4 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_5.1, ← FixedEC5P3P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_5 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_6.1, ← FixedEC5P3P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_6 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_7.1, ← FixedEC5P3P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_7 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_8.1, ← FixedEC5P3P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_8 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEC5P3P2.source_9.1, ← FixedEC5P3P2.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEC5P3P2.price_9 u hl hr using 2 <;> norm_num [FixedEC5P3P2.bounds] <;> ring

theorem FixedEP2.certificate : FixedCertificate .EP2 FixedEP2.row FixedEP2.bounds := by
  refine ⟨by decide +kernel, FixedEP2.balance_positive.1,
    FixedEP2.balance_positive.2.1, FixedEP2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 3, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP2.source_0.1, ← FixedEP2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2.price_0 u hl hr using 2 <;> norm_num [FixedEP2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP2.source_1.1, ← FixedEP2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2.price_1 u hl hr using 2 <;> norm_num [FixedEP2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP2.source_2.1, ← FixedEP2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2.price_2 u hl hr using 2 <;> norm_num [FixedEP2.bounds] <;> ring

theorem FixedEP2P2.certificate : FixedCertificate .EP2P2 FixedEP2P2.row FixedEP2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP2P2.balance_positive.1,
    FixedEP2P2.balance_positive.2.1, FixedEP2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 4, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP2P2.source_0.1, ← FixedEP2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP2P2.source_1.1, ← FixedEP2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP2P2.source_2.1, ← FixedEP2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP2P2.source_3.1, ← FixedEP2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP2P2.bounds] <;> ring

theorem FixedEP2P2P2.certificate : FixedCertificate .EP2P2P2 FixedEP2P2P2.row FixedEP2P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP2P2P2.balance_positive.1,
    FixedEP2P2P2.balance_positive.2.1, FixedEP2P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 4, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP2P2P2.source_0.1, ← FixedEP2P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP2P2P2.source_1.1, ← FixedEP2P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP2P2P2.source_2.1, ← FixedEP2P2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP2P2P2.source_3.1, ← FixedEP2P2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP2P2P2.bounds] <;> ring

theorem FixedEP2P2P2P2.certificate : FixedCertificate .EP2P2P2P2 FixedEP2P2P2P2.row FixedEP2P2P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP2P2P2P2.balance_positive.1,
    FixedEP2P2P2P2.balance_positive.2.1, FixedEP2P2P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 4, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2.source_0.1, ← FixedEP2P2P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2.source_1.1, ← FixedEP2P2P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2.source_2.1, ← FixedEP2P2P2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2.source_3.1, ← FixedEP2P2P2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2.bounds] <;> ring

theorem FixedEP2P2P2P2P2.certificate : FixedCertificate .EP2P2P2P2P2 FixedEP2P2P2P2P2.row FixedEP2P2P2P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP2P2P2P2P2.balance_positive.1,
    FixedEP2P2P2P2P2.balance_positive.2.1, FixedEP2P2P2P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 2, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2P2.source_0.1, ← FixedEP2P2P2P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP2P2P2P2P2.source_1.1, ← FixedEP2P2P2P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP2P2P2P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP2P2P2P2P2.bounds] <;> ring

theorem FixedEP3P2P2.certificate : FixedCertificate .EP3P2P2 FixedEP3P2P2.row FixedEP3P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP3P2P2.balance_positive.1,
    FixedEP3P2P2.balance_positive.2.1, FixedEP3P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 10, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_0.1, ← FixedEP3P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_1.1, ← FixedEP3P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_2.1, ← FixedEP3P2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_3.1, ← FixedEP3P2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_4.1, ← FixedEP3P2P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_4 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_5.1, ← FixedEP3P2P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_5 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_6.1, ← FixedEP3P2P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_6 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_7.1, ← FixedEP3P2P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_7 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_8.1, ← FixedEP3P2P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_8 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP3P2P2.source_9.1, ← FixedEP3P2P2.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P2P2.price_9 u hl hr using 2 <;> norm_num [FixedEP3P2P2.bounds] <;> ring

theorem FixedEP3P3P2P2.certificate : FixedCertificate .EP3P3P2P2 FixedEP3P3P2P2.row FixedEP3P3P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP3P3P2P2.balance_positive.1,
    FixedEP3P3P2P2.balance_positive.2.1, FixedEP3P3P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 9, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_0.1, ← FixedEP3P3P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_1.1, ← FixedEP3P3P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_2.1, ← FixedEP3P3P2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_3.1, ← FixedEP3P3P2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_4.1, ← FixedEP3P3P2P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_4 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_5.1, ← FixedEP3P3P2P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_5 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_6.1, ← FixedEP3P3P2P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_6 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_7.1, ← FixedEP3P3P2P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_7 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP3P3P2P2.source_8.1, ← FixedEP3P3P2P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP3P3P2P2.price_8 u hl hr using 2 <;> norm_num [FixedEP3P3P2P2.bounds] <;> ring

theorem FixedEP4P3.certificate : FixedCertificate .EP4P3 FixedEP4P3.row FixedEP4P3.bounds := by
  refine ⟨by decide +kernel, FixedEP4P3.balance_positive.1,
    FixedEP4P3.balance_positive.2.1, FixedEP4P3.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 15, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP4P3.source_0.1, ← FixedEP4P3.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_0 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP4P3.source_1.1, ← FixedEP4P3.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_1 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP4P3.source_2.1, ← FixedEP4P3.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_2 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP4P3.source_3.1, ← FixedEP4P3.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_3 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP4P3.source_4.1, ← FixedEP4P3.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_4 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP4P3.source_5.1, ← FixedEP4P3.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_5 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP4P3.source_6.1, ← FixedEP4P3.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_6 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP4P3.source_7.1, ← FixedEP4P3.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_7 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP4P3.source_8.1, ← FixedEP4P3.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_8 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP4P3.source_9.1, ← FixedEP4P3.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_9 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 10
    unfold FixedTypeBound
    rw [FixedEP4P3.source_10.1, ← FixedEP4P3.source_10.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_10 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 11
    unfold FixedTypeBound
    rw [FixedEP4P3.source_11.1, ← FixedEP4P3.source_11.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_11 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 12
    unfold FixedTypeBound
    rw [FixedEP4P3.source_12.1, ← FixedEP4P3.source_12.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_12 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 13
    unfold FixedTypeBound
    rw [FixedEP4P3.source_13.1, ← FixedEP4P3.source_13.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_13 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 14
    unfold FixedTypeBound
    rw [FixedEP4P3.source_14.1, ← FixedEP4P3.source_14.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP4P3.price_14 u hl hr using 2 <;> norm_num [FixedEP4P3.bounds] <;> ring

theorem FixedEP5.certificate : FixedCertificate .EP5 FixedEP5.row FixedEP5.bounds := by
  refine ⟨by decide +kernel, FixedEP5.balance_positive.1,
    FixedEP5.balance_positive.2.1, FixedEP5.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 10, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP5.source_0.1, ← FixedEP5.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_0 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP5.source_1.1, ← FixedEP5.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_1 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP5.source_2.1, ← FixedEP5.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_2 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP5.source_3.1, ← FixedEP5.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_3 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP5.source_4.1, ← FixedEP5.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_4 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP5.source_5.1, ← FixedEP5.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_5 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP5.source_6.1, ← FixedEP5.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_6 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP5.source_7.1, ← FixedEP5.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_7 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP5.source_8.1, ← FixedEP5.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_8 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP5.source_9.1, ← FixedEP5.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5.price_9 u hl hr using 2 <;> norm_num [FixedEP5.bounds] <;> ring

theorem FixedEP5P2P2.certificate : FixedCertificate .EP5P2P2 FixedEP5P2P2.row FixedEP5P2P2.bounds := by
  refine ⟨by decide +kernel, FixedEP5P2P2.balance_positive.1,
    FixedEP5P2P2.balance_positive.2.1, FixedEP5P2P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 15, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_0.1, ← FixedEP5P2P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_0 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_1.1, ← FixedEP5P2P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_1 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_2.1, ← FixedEP5P2P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_2 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_3.1, ← FixedEP5P2P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_3 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_4.1, ← FixedEP5P2P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_4 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_5.1, ← FixedEP5P2P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_5 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_6.1, ← FixedEP5P2P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_6 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_7.1, ← FixedEP5P2P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_7 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_8.1, ← FixedEP5P2P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_8 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_9.1, ← FixedEP5P2P2.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_9 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 10
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_10.1, ← FixedEP5P2P2.source_10.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_10 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 11
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_11.1, ← FixedEP5P2P2.source_11.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_11 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 12
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_12.1, ← FixedEP5P2P2.source_12.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_12 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 13
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_13.1, ← FixedEP5P2P2.source_13.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_13 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 14
    unfold FixedTypeBound
    rw [FixedEP5P2P2.source_14.1, ← FixedEP5P2P2.source_14.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2P2.price_14 u hl hr using 2 <;> norm_num [FixedEP5P2P2.bounds] <;> ring

theorem FixedEP5P3.certificate : FixedCertificate .EP5P3 FixedEP5P3.row FixedEP5P3.bounds := by
  refine ⟨by decide +kernel, FixedEP5P3.balance_positive.1,
    FixedEP5P3.balance_positive.2.1, FixedEP5P3.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 20, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP5P3.source_0.1, ← FixedEP5P3.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_0 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP5P3.source_1.1, ← FixedEP5P3.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_1 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP5P3.source_2.1, ← FixedEP5P3.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_2 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP5P3.source_3.1, ← FixedEP5P3.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_3 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP5P3.source_4.1, ← FixedEP5P3.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_4 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP5P3.source_5.1, ← FixedEP5P3.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_5 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP5P3.source_6.1, ← FixedEP5P3.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_6 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP5P3.source_7.1, ← FixedEP5P3.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_7 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP5P3.source_8.1, ← FixedEP5P3.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_8 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP5P3.source_9.1, ← FixedEP5P3.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_9 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 10
    unfold FixedTypeBound
    rw [FixedEP5P3.source_10.1, ← FixedEP5P3.source_10.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_10 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 11
    unfold FixedTypeBound
    rw [FixedEP5P3.source_11.1, ← FixedEP5P3.source_11.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_11 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 12
    unfold FixedTypeBound
    rw [FixedEP5P3.source_12.1, ← FixedEP5P3.source_12.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_12 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 13
    unfold FixedTypeBound
    rw [FixedEP5P3.source_13.1, ← FixedEP5P3.source_13.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_13 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 14
    unfold FixedTypeBound
    rw [FixedEP5P3.source_14.1, ← FixedEP5P3.source_14.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_14 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 15
    unfold FixedTypeBound
    rw [FixedEP5P3.source_15.1, ← FixedEP5P3.source_15.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_15 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 16
    unfold FixedTypeBound
    rw [FixedEP5P3.source_16.1, ← FixedEP5P3.source_16.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_16 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 17
    unfold FixedTypeBound
    rw [FixedEP5P3.source_17.1, ← FixedEP5P3.source_17.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_17 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 18
    unfold FixedTypeBound
    rw [FixedEP5P3.source_18.1, ← FixedEP5P3.source_18.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_18 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring
  · change FixedTypeBound _ _ _ 19
    unfold FixedTypeBound
    rw [FixedEP5P3.source_19.1, ← FixedEP5P3.source_19.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3.price_19 u hl hr using 2 <;> norm_num [FixedEP5P3.bounds] <;> ring

theorem FixedEP5P3P2.certificate : FixedCertificate .EP5P3P2 FixedEP5P3P2.row FixedEP5P3P2.bounds := by
  refine ⟨by decide +kernel, FixedEP5P3P2.balance_positive.1,
    FixedEP5P3P2.balance_positive.2.1, FixedEP5P3P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 20, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_0.1, ← FixedEP5P3P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_0 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_1.1, ← FixedEP5P3P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_1 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_2.1, ← FixedEP5P3P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_2 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_3.1, ← FixedEP5P3P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_3 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_4.1, ← FixedEP5P3P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_4 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_5.1, ← FixedEP5P3P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_5 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_6.1, ← FixedEP5P3P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_6 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_7.1, ← FixedEP5P3P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_7 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_8.1, ← FixedEP5P3P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_8 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_9.1, ← FixedEP5P3P2.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_9 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 10
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_10.1, ← FixedEP5P3P2.source_10.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_10 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 11
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_11.1, ← FixedEP5P3P2.source_11.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_11 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 12
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_12.1, ← FixedEP5P3P2.source_12.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_12 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 13
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_13.1, ← FixedEP5P3P2.source_13.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_13 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 14
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_14.1, ← FixedEP5P3P2.source_14.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_14 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 15
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_15.1, ← FixedEP5P3P2.source_15.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_15 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 16
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_16.1, ← FixedEP5P3P2.source_16.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_16 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 17
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_17.1, ← FixedEP5P3P2.source_17.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_17 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 18
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_18.1, ← FixedEP5P3P2.source_18.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_18 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 19
    unfold FixedTypeBound
    rw [FixedEP5P3P2.source_19.1, ← FixedEP5P3P2.source_19.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P3P2.price_19 u hl hr using 2 <;> norm_num [FixedEP5P3P2.bounds] <;> ring

theorem FixedS2.certificate : FixedCertificate .S2 FixedS2.row FixedS2.bounds := by
  refine ⟨by decide +kernel, FixedS2.balance_positive.1,
    FixedS2.balance_positive.2.1, FixedS2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 3, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedS2.source_0.1, ← FixedS2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedS2.price_0 u hl hr using 2 <;> norm_num [FixedS2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedS2.source_1.1, ← FixedS2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedS2.price_1 u hl hr using 2 <;> norm_num [FixedS2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedS2.source_2.1, ← FixedS2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedS2.price_2 u hl hr using 2 <;> norm_num [FixedS2.bounds] <;> ring

theorem FixedEP5P2.certificate : FixedCertificate .EP5P2 FixedEP5P2.row FixedEP5P2.bounds := by
  refine ⟨by decide +kernel, FixedEP5P2.balance_positive.1,
    FixedEP5P2.balance_positive.2.1, FixedEP5P2.balance_positive.2.2, ?_⟩
  change ∀ tau : Fin 15, FixedTypeBound _ _ _ tau
  intro tau
  fin_cases tau
  · change FixedTypeBound _ _ _ 0
    unfold FixedTypeBound
    rw [FixedEP5P2.source_0.1, ← FixedEP5P2.source_0.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_0 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 1
    unfold FixedTypeBound
    rw [FixedEP5P2.source_1.1, ← FixedEP5P2.source_1.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_1 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 2
    unfold FixedTypeBound
    rw [FixedEP5P2.source_2.1, ← FixedEP5P2.source_2.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_2 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 3
    unfold FixedTypeBound
    rw [FixedEP5P2.source_3.1, ← FixedEP5P2.source_3.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_3 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 4
    unfold FixedTypeBound
    rw [FixedEP5P2.source_4.1, ← FixedEP5P2.source_4.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_4 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 5
    unfold FixedTypeBound
    rw [FixedEP5P2.source_5.1, ← FixedEP5P2.source_5.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_5 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 6
    unfold FixedTypeBound
    rw [FixedEP5P2.source_6.1, ← FixedEP5P2.source_6.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_6 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 7
    unfold FixedTypeBound
    rw [FixedEP5P2.source_7.1, ← FixedEP5P2.source_7.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_7 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 8
    unfold FixedTypeBound
    rw [FixedEP5P2.source_8.1, ← FixedEP5P2.source_8.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_8 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 9
    unfold FixedTypeBound
    rw [FixedEP5P2.source_9.1, ← FixedEP5P2.source_9.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_9 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 10
    unfold FixedTypeBound
    rw [FixedEP5P2.source_10.1, ← FixedEP5P2.source_10.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_10 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 11
    unfold FixedTypeBound
    rw [FixedEP5P2.source_11.1, ← FixedEP5P2.source_11.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_11 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 12
    unfold FixedTypeBound
    rw [FixedEP5P2.source_12.1, ← FixedEP5P2.source_12.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_12 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 13
    unfold FixedTypeBound
    rw [FixedEP5P2.source_13.1, ← FixedEP5P2.source_13.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_13 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring
  · change FixedTypeBound _ _ _ 14
    unfold FixedTypeBound
    rw [FixedEP5P2.source_14.1, ← FixedEP5P2.source_14.2.1]
    dsimp only
    intro u hl hr
    convert FixedEP5P2.price_14 u hl hr using 2 <;> norm_num [FixedEP5P2.bounds] <;> ring

theorem lower_fixed_certificate (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) :
    ∃ r prices, FixedCertificate c r prices := by
  cases c with
  | EC10 => exact False.elim ((show Cell.EC10 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4 => exact False.elim ((show Cell.EC4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4C4 => exact False.elim ((show Cell.EC4C4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4C4P2 => exact False.elim ((show Cell.EC4C4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P2 => exact False.elim ((show Cell.EC4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P2P2 => exact False.elim ((show Cell.EC4P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P2P2P2 => exact False.elim ((show Cell.EC4P2P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P3 => exact False.elim ((show Cell.EC4P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P3P2 => exact False.elim ((show Cell.EC4P3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P3P3 => exact False.elim ((show Cell.EC4P3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P4 => exact False.elim ((show Cell.EC4P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P4P2 => exact False.elim ((show Cell.EC4P4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P5 => exact False.elim ((show Cell.EC4P5 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC4P6 => exact False.elim ((show Cell.EC4P6 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5 => exact False.elim ((show Cell.EC5 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5C4 => exact False.elim ((show Cell.EC5C4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5P2 => exact False.elim ((show Cell.EC5P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5P2P2 => exact False.elim ((show Cell.EC5P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5P3 => exact False.elim ((show Cell.EC5P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5P3P2 => exact ⟨_, _, FixedEC5P3P2.certificate⟩
  | EC5P4 => exact False.elim ((show Cell.EC5P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC5P5 => exact False.elim ((show Cell.EC5P5 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6 => exact False.elim ((show Cell.EC6 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6C4 => exact False.elim ((show Cell.EC6C4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6P2 => exact False.elim ((show Cell.EC6P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6P2P2 => exact False.elim ((show Cell.EC6P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6P3 => exact False.elim ((show Cell.EC6P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC6P4 => exact False.elim ((show Cell.EC6P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC7 => exact False.elim ((show Cell.EC7 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC7P2 => exact False.elim ((show Cell.EC7P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC7P3 => exact False.elim ((show Cell.EC7P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC8 => exact False.elim ((show Cell.EC8 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC8P2 => exact False.elim ((show Cell.EC8P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EC9 => exact False.elim ((show Cell.EC9 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP10 => exact False.elim ((show Cell.EP10 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP2 => exact ⟨_, _, FixedEP2.certificate⟩
  | EP2P2 => exact ⟨_, _, FixedEP2P2.certificate⟩
  | EP2P2P2 => exact ⟨_, _, FixedEP2P2P2.certificate⟩
  | EP2P2P2P2 => exact ⟨_, _, FixedEP2P2P2P2.certificate⟩
  | EP2P2P2P2P2 => exact ⟨_, _, FixedEP2P2P2P2P2.certificate⟩
  | EP3 => exact False.elim ((show Cell.EP3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P2 => exact False.elim ((show Cell.EP3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P2P2 => exact ⟨_, _, FixedEP3P2P2.certificate⟩
  | EP3P2P2P2 => exact False.elim ((show Cell.EP3P2P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3 => exact False.elim ((show Cell.EP3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3P2 => exact False.elim ((show Cell.EP3P3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3P2P2 => exact ⟨_, _, FixedEP3P3P2P2.certificate⟩
  | EP3P3P3 => exact False.elim ((show Cell.EP3P3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4 => exact False.elim ((show Cell.EP4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2 => exact False.elim ((show Cell.EP4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2P2 => exact False.elim ((show Cell.EP4P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2P2P2 => exact False.elim ((show Cell.EP4P2P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P3 => exact ⟨_, _, FixedEP4P3.certificate⟩
  | EP4P3P2 => exact False.elim ((show Cell.EP4P3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P3P3 => exact False.elim ((show Cell.EP4P3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P4 => exact False.elim ((show Cell.EP4P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P4P2 => exact False.elim ((show Cell.EP4P4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP5 => exact ⟨_, _, FixedEP5.certificate⟩
  | EP5P2 => exact ⟨_, _, FixedEP5P2.certificate⟩
  | EP5P2P2 => exact ⟨_, _, FixedEP5P2P2.certificate⟩
  | EP5P3 => exact ⟨_, _, FixedEP5P3.certificate⟩
  | EP5P3P2 => exact ⟨_, _, FixedEP5P3P2.certificate⟩
  | EP5P4 => exact False.elim ((show Cell.EP5P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP5P5 => exact False.elim ((show Cell.EP5P5 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP6 => exact False.elim ((show Cell.EP6 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP6P2 => exact False.elim ((show Cell.EP6P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP6P2P2 => exact False.elim ((show Cell.EP6P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP6P3 => exact False.elim ((show Cell.EP6P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP6P4 => exact False.elim ((show Cell.EP6P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP7 => exact False.elim ((show Cell.EP7 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP7P2 => exact False.elim ((show Cell.EP7P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP7P3 => exact False.elim ((show Cell.EP7P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP8 => exact False.elim ((show Cell.EP8 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP8P2 => exact False.elim ((show Cell.EP8P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP9 => exact False.elim ((show Cell.EP9 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | K13 => exact False.elim ((show Cell.K13 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | P => exact False.elim ((show Cell.P ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | Q => exact False.elim ((show Cell.Q ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | S0 => exact False.elim ((show Cell.S0 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | S1 => exact False.elim ((show Cell.S1 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | S2 => exact ⟨_, _, FixedS2.certificate⟩
  | X => exact False.elim ((show Cell.X ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)

theorem common_price (i : Fin 5) {t : ℝ}
    (lo : (((commonDomains[i.val]?.getD (0,0)).1 : Rat) : ℝ) ≤ t)
    (hi : t ≤ (((commonDomains[i.val]?.getD (0,0)).2 : Rat) : ℝ)) :
    ((commonPrices[i.val]?.getD 0 : Rat) : ℝ) ≤ censusPrice t := by
  fin_cases i
  · apply le_trans ?_ (common_price_0 t ?_ ?_) <;> norm_num [commonDomains, commonPrices] at * <;> assumption
  · apply le_trans ?_ (common_price_1 t ?_ ?_) <;> norm_num [commonDomains, commonPrices] at * <;> assumption
  · apply le_trans ?_ (common_price_2 t ?_ ?_) <;> norm_num [commonDomains, commonPrices] at * <;> assumption
  · apply le_trans ?_ (common_price_3 t ?_ ?_) <;> norm_num [commonDomains, commonPrices] at * <;> assumption
  · apply le_trans ?_ (common_price_4 t ?_ ?_) <;> norm_num [commonDomains, commonPrices] at * <;> assumption

end
end Riesz10S3.CellCert

#print axioms Riesz10S3.CellCert.lower_fixed_certificate
#print axioms Riesz10S3.CellCert.common_price
