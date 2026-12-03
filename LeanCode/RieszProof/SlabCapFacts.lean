import RieszProof.SlabSupport
import RieszProof.SlabS2Prices
import RieszProof.CellSlabRegions.S0
import RieszProof.VerifiedPowers

noncomputable section
namespace Riesz10S3.Slabs
open Moments ScalarBivar CellCert.SlabRects

private theorem s0_test {y x : ℝ} (yl : 0.005 ≤ y) (yh : y ≤ 1.7) (xl : 0 ≤ x) (xh : x ≤ 4.71) :
    0 < eval s0 y x := S0.positive
  (by norm_num [S0.box] at *; exact yl) (by norm_num [S0.box] at *; exact yh)
  (by norm_num [S0.box] at *; exact xl) (by norm_num [S0.box] at *; exact xh)

theorem capRectangles_verified {y : ℝ} (lo : 0.14 ≤ y) (hi : y ≤ 1.7) : CapRectangles y where
  debit x xl xh := s0_test (by linarith) hi xl xh
  smallDebit yh _ xl xh := s2SmallDebitTest lo yh xl xh
  smallCredit yh _ xl xh := s2SmallCreditTest lo yh xl xh
  largeCredit yl _ xl xh := s2LargeCreditTest yl hi xl xh

theorem s0_price_verified {y x : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) (hx : 0 ≤ x)
    (hx' : x ≤ 4.71) : -0.00152 * (innerDot x)^2 < normalized y x :=
  s0_scalar hy hu hx hx' (s0_test hy hu hx hx')

/-- No weak non-P competitor in S0, using the original C10 coefficient array. -/
theorem s0_excluded_verified {y : ℝ} (hy : 0.005 ≤ y) (hu : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hn : ¬ Congruent X P)
    (hc : S3N10.InCell 1000 (S3N10.ivS (-1000,-950) (-799,570) (-1000,570)) X) : False :=
  s0_excluded hy hu hX hw hn (powerGap_nonneg hX.1 7 (by decide)) hc (fun _ xl xh => s0_test hy hu xl xh)

/-- The cap 0.485 for every physical pair of an S2 competitor, with all C10 inputs discharged. -/
theorem s2_support_verified {y : ℝ} (hy : 0.14 ≤ y) (hu : y ≤ 1.7) {X : Cloud}
    (hX : IsConfiguration X) (hw : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hn : ¬ Congruent X P)
    (hc : S2Cell X) : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) < 0.485 :=
  s2_support hy hu hX hw hn (powerGap_nonneg hX.1 7 (by decide)) hc (capRectangles_verified hy hu)

end Riesz10S3.Slabs

