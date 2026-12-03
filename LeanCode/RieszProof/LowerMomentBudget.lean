import RieszProof.LowerPriceEnclosure
import RieszProof.ScalarRegions.LowerMoment

noncomputable section
namespace Riesz10S3.Middle
open Moments ScalarBivar

theorem full_moment_price {y x : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) (hx : 0 ≤ x) (hu : x ≤ 4.71) :
    -(0.0213*y)*(L x/(27*(6-x))) ≤ phi (1+y) x / h' (1+y) :=
  lower_moment_from_test lo hi hx hu (Regions.LowerMoment.positive
    (by norm_num [Regions.LowerMoment.box]; linarith) (by norm_num [Regions.LowerMoment.box]; linarith)
    (by simpa [Regions.LowerMoment.box] using hx) (by norm_num [Regions.LowerMoment.box]; linarith))

theorem certified_lower_moment_budget {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 0.18) {X : Cloud}
    (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hmin : ∀ Y, IsConfiguration Y → energy (2*(1+y)) X ≤ energy (2*(1+y)) Y) :
    harmonicGap X ≤ 639/377090 ∧ centroidSq X ≤ 0.65*harmonicJ X := by
  apply lower_noncore_budget (p:=1+y) (by linarith) (by linarith) hX hmin hn
  simpa using full_moment_from_prices lo hi hX hn (hmin P harmonic_endpoint.1)
    (fun _ lx ux => full_moment_price lo hi lx ux)

#print axioms certified_lower_moment_budget
end Riesz10S3.Middle
