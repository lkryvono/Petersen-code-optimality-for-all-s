import RieszProof.CellCertC8
import RieszProof.CellCertCover
import RieszProof.MiddleLowerTheorem
import RieszProof.BandTarget

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments

/-- The published lower fixed row and its rational one-edge prices. -/
def fixedData : Cell → FixedRow × List Rat
  | .EC5P3P2 => (FixedEC5P3P2.row, FixedEC5P3P2.bounds)
  | .EP2 => (FixedEP2.row, FixedEP2.bounds)
  | .EP2P2 => (FixedEP2P2.row, FixedEP2P2.bounds)
  | .EP2P2P2 => (FixedEP2P2P2.row, FixedEP2P2P2.bounds)
  | .EP2P2P2P2 => (FixedEP2P2P2P2.row, FixedEP2P2P2P2.bounds)
  | .EP2P2P2P2P2 => (FixedEP2P2P2P2P2.row, FixedEP2P2P2P2P2.bounds)
  | .EP3P2P2 => (FixedEP3P2P2.row, FixedEP3P2P2.bounds)
  | .EP3P3P2P2 => (FixedEP3P3P2P2.row, FixedEP3P3P2P2.bounds)
  | .EP4P3 => (FixedEP4P3.row, FixedEP4P3.bounds)
  | .EP5 => (FixedEP5.row, FixedEP5.bounds)
  | .EP5P2 => (FixedEP5P2.row, FixedEP5P2.bounds)
  | .EP5P2P2 => (FixedEP5P2P2.row, FixedEP5P2P2.bounds)
  | .EP5P3 => (FixedEP5P3.row, FixedEP5P3.bounds)
  | .EP5P3P2 => (FixedEP5P3P2.row, FixedEP5P3P2.bounds)
  | .S2 => (FixedS2.row, FixedS2.bounds)
  | _ => (FixedEP2.row, FixedEP2.bounds)

def labelPriceSumRat (c : Cell) (prices : List Rat) : Rat :=
  ∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), prices[c.lab.tyc i j]?.getD 0

def weightedPrices (c : Cell) (prices : List Rat) : Rat :=
  ((counts c).pairCounts.zip prices).foldl (fun s (n,p) => s + (n : Rat)*p) 0

def fixedGeometry (c : Cell) : Prop :=
  0 < c.cert.q0 ∧ ∀ i j : Fin 10, i ≠ j →
    c.lab.tyc i j < (counts c).pairCounts.length ∧ 1 ≤ (c.cert.iv (c.lab.tyc i j)).2

instance (c : Cell) : Decidable (fixedGeometry c) := by unfold fixedGeometry; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixed_registered (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) :
    FixedCertificate c (fixedData c).1 (fixedData c).2 ∧ fixedGeometry c ∧
      labelPriceSumRat c (fixedData c).2 = weightedPrices c (fixedData c).2 := by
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
  | EC5P3P2 => exact ⟨FixedEC5P3P2.certificate, by decide +kernel, by decide +kernel⟩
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
  | EP2 => exact ⟨FixedEP2.certificate, by decide +kernel, by decide +kernel⟩
  | EP2P2 => exact ⟨FixedEP2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP2P2P2 => exact ⟨FixedEP2P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP2P2P2P2 => exact ⟨FixedEP2P2P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP2P2P2P2P2 => exact ⟨FixedEP2P2P2P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP3 => exact False.elim ((show Cell.EP3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P2 => exact False.elim ((show Cell.EP3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P2P2 => exact ⟨FixedEP3P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP3P2P2P2 => exact False.elim ((show Cell.EP3P2P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3 => exact False.elim ((show Cell.EP3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3P2 => exact False.elim ((show Cell.EP3P3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP3P3P2P2 => exact ⟨FixedEP3P3P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP3P3P3 => exact False.elim ((show Cell.EP3P3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4 => exact False.elim ((show Cell.EP4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2 => exact False.elim ((show Cell.EP4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2P2 => exact False.elim ((show Cell.EP4P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P2P2P2 => exact False.elim ((show Cell.EP4P2P2P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P3 => exact ⟨FixedEP4P3.certificate, by decide +kernel, by decide +kernel⟩
  | EP4P3P2 => exact False.elim ((show Cell.EP4P3P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P3P3 => exact False.elim ((show Cell.EP4P3P3 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P4 => exact False.elim ((show Cell.EP4P4 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP4P4P2 => exact False.elim ((show Cell.EP4P4P2 ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)
  | EP5 => exact ⟨FixedEP5.certificate, by decide +kernel, by decide +kernel⟩
  | EP5P2 => exact ⟨FixedEP5P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP5P2P2 => exact ⟨FixedEP5P2P2.certificate, by decide +kernel, by decide +kernel⟩
  | EP5P3 => exact ⟨FixedEP5P3.certificate, by decide +kernel, by decide +kernel⟩
  | EP5P3P2 => exact ⟨FixedEP5P3P2.certificate, by decide +kernel, by decide +kernel⟩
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
  | S2 => exact ⟨FixedS2.certificate, by decide +kernel, by decide +kernel⟩
  | X => exact False.elim ((show Cell.X ∉ lowerFixed ++ [.EP5P2] by decide +kernel) hc)

private theorem fixed_from_interval (c : Cell) (r : FixedRow) (prices : List Rat)
    (hcert : FixedCertificate c r prices) (hg : fixedGeometry c)
    {i j : Fin 10} (hij : i < j) {t : ℝ} (hiv : InIv c.cert (c.lab.tyc i j) t) :
    (((prices[c.lab.tyc i j]?.getD 0 : Rat) : ℝ)) ≤ fixedPrice r
      ((List.range 11).map (combined c.cert r (c.lab.tyc i j))) (loc c.cert (c.lab.tyc i j) t) t := by
  let τ := c.lab.tyc i j
  have hw := (hg.2 i j hij.ne).2
  have huv := hiv.loc hw
  have ht := hcert.2.2.2.2 ⟨τ, (hg.2 i j hij.ne).1⟩ (loc c.cert τ t) huv.1 huv.2
  have hq : (c.cert.q0 : ℝ) ≠ 0 := by exact_mod_cast hg.1.ne'
  have hwidth : ((c.cert.iv τ).2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
  have eqt : ((edgeInterval c.cert τ).1 : ℝ) +
      (((edgeInterval c.cert τ).2 : ℝ) - ((edgeInterval c.cert τ).1 : ℝ)) * loc c.cert τ t = t := by
    unfold edgeInterval loc
    push_cast
    field_simp [hq,hwidth]
    ring
  rw [eqt] at ht
  exact ht

def fixedColumnsValue (c : Cell) (r : FixedRow) (X : Cloud) (i j : Fin 10) : ℝ :=
  chebSeries (loc c.cert (c.lab.tyc i j) (inner ℝ (X i) (X j)))
    ((List.range 11).map (combined c.cert r (c.lab.tyc i j))) / (10^7 * 2^40)

def actualFixedPrice (c : Cell) (r : FixedRow) (X : Cloud) (i j : Fin 10) : ℝ :=
  fixedPrice r ((List.range 11).map (combined c.cert r (c.lab.tyc i j)))
    (loc c.cert (c.lab.tyc i j) (inner ℝ (X i) (X j))) (inner ℝ (X i) (X j))

/-- The registered row prices bound the sum on the 45 physical unordered edges. -/
theorem lower_fixed_price_sum (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) {X : Cloud}
    (hin : InCell (denominatorFor c) (intervalsFor c) X) :
    (weightedPrices c (fixedData c).2 : ℝ) ≤ pairSum (actualFixedPrice c (fixedData c).1 X) := by
  obtain ⟨cert,hg,hsum⟩ := fixed_registered c hc
  have hiv := inIv_of_inCell _ _ _ _ (interval_fits c) X hin
  have h := pairSum_le (fun i j hij => fixed_from_interval c _ _ cert hg hij (hiv i j hij.ne))
  have he : ((labelPriceSumRat c (fixedData c).2 : Rat) : ℝ) =
      pairSum (fun i j => ((((fixedData c).2[c.lab.tyc i j]?.getD 0) : Rat) : ℝ)) := by
    simp [labelPriceSumRat,pairSum]
  exact (hsum ▸ he ▸ h : _)
end Riesz10S3.Middle