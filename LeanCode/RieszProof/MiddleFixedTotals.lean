import RieszProof.MiddleFixedRows
import RieszProof.ConformalCentroid

noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments

def hVal (t : ℝ) := 1/(2*(1-t)) - 1/2
def cVal (t : ℝ) := 2*t+2/9
def fVal (t : ℝ) := 2*t^2-1/3
def jVal (t : ℝ) := (54/5)*contactProduct t^2/denominator t
def cubicVal (t : ℝ) := 2*t^3-t+1/9
def seventhVal (t : ℝ) := (3*(1+t))^7/seventhMean-1
def bandVal (t : ℝ) := ((3*(1+t))^7-seventhMean)/300000 +
  ((3*(1+t))^6/62500-0.0106)*contactProduct t^2
def dotSum (X : Cloud) (f : ℝ → ℝ) := pairSum (fun i j => f (inner ℝ (X i) (X j)))

theorem sum_h {X : Cloud} (hX : IsConfiguration X) : dotSum X hVal = harmonicGap X := by
  have hp (t : ℝ) : 1/(2*(1-t)) = pot t := by unfold pot; rw [show 2*(1-t) = 2-2*t by ring]
  unfold dotSum hVal
  simp only [hp, pairSum_sub, pairSum_const]
  have he : energyE X = pairSum (fun i j => pot (inner ℝ (X i) (X j))) := energyE_eq_pot X hX.1
  rw [← he, ← energyE_gap]; ring

theorem sum_c {X : Cloud} (hX : IsConfiguration X) : dotSum X cVal = centroidSq X := by
  unfold dotSum cVal
  simp only [pairSum_add,pairSum_mul_left,pairSum_const]
  change _ = ‖∑ i, X i‖^2
  rw [← centroidBudget_eq_norm hX.1]; unfold centroidBudget; ring

theorem sum_f {X : Cloud} (hX : IsConfiguration X) : dotSum X fVal = frameDefect X := by
  unfold dotSum fVal
  simp only [pairSum_sub,pairSum_mul_left,pairSum_const]
  rw [← frameError_eq_defect hX, unordered_frame hX.1]; ring

theorem sum_j {X : Cloud} (hs : Separated X) : dotSum X jVal = harmonicJ X := by
  rw [← weightSum_eq_harmonicJ hs]
  unfold dotSum weightSum
  refine pairSum_congr fun i j hij => ?_
  have cap := hs i j hij.ne
  let t := inner ℝ (X i) (X j)
  change jVal t = collarWeight t
  have h1 : 1-t ≠ 0 := by dsimp [t]; linarith only [cap]
  have h2 : 23-18*t ≠ 0 := by dsimp [t]; linarith only [cap]
  unfold jVal collarWeight denominator contactProduct qP
  field_simp [h1,h2]

theorem cubic_row_nonneg {X : Cloud} (hX : IsConfiguration X) : 0 ≤ dotSum X cubicVal := by
  let t (i j : Fin 10) := inner ℝ (X i) (X j)
  have hd (i : Fin 10) : t i i = 1 := by simp [t,hX.1]
  have he := sum_all_eq_diag (fun i j => 8*(t i j)^3-4*t i j)
    (fun i j => by dsimp [t]; rw [real_inner_comm (X i) (X j)])
  have hm : 0 ≤ ∑ i, ∑ j, (8*(t i j)^3-4*t i j) := CAP.LP.M3_nonneg X hX.1
  have hd' (i : Fin 10) : 8*t i i^3 -4*t i i = 4 := by rw [hd]; norm_num
  simp only [hd', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    pairSum_sub, pairSum_mul_left] at he
  change 0 ≤ pairSum (fun i j => 2*(t i j)^3-t i j+1/9)
  simp only [pairSum_sub,pairSum_add,pairSum_mul_left,pairSum_const]
  linarith only [hm,he]

theorem sum_seventh (X : Cloud) :
    dotSum X seventhVal = powerGap 7 X / seventhMean := by
  unfold dotSum seventhVal powerGap edges Moments.shiftedDot
  rw [sum_sigma]
  simp only [← filter_lt_eq_Ioi, div_eq_inv_mul, pairSum_sub, pairSum_mul_left, pairSum_const]
  unfold pairSum
  norm_num [seventhMean]
  ring

theorem band_row_identity (X : Cloud) (a : ℝ) :
    bandTarget a X = harmonicGap X + a * dotSum X bandVal := by
  have hL (t : ℝ) : L (3*(1+t))/81 = contactProduct t ^ 2 := by unfold L contactProduct; ring
  unfold bandTarget dotSum bandVal powerGap edges Moments.shiftedDot bandSummand
  simp only [sum_sigma, ← filter_lt_eq_Ioi, hL, div_eq_inv_mul, pairSum_add, pairSum_sub,
    pairSum_mul_left, pairSum_const]
  unfold pairSum seventhMean
  ring

def debit (r : FixedRow) (t : ℝ) :=
  (r.μ0*cVal t + r.μ1*fVal t + r.μ2*(12*hVal t+5*jVal t/12-cVal t) +
    r.μ3*cubicVal t + r.μ4*seventhVal t + r.μ5*(0.65*jVal t-cVal t) +
    r.μ6*(0.001695/45-hVal t)) / 10^7

theorem debit_nonneg {X : Cloud} (hX : IsConfiguration X) (hs : Separated X)
    (hboost : centroidSq X ≤ 12*harmonicGap X + 5/12*harmonicJ X)
    (hcent : centroidSq X ≤ 0.65*harmonicJ X) (hH : harmonicGap X ≤ 639/377090)
    (h7 : 0 ≤ powerGap 7 X) (r : FixedRow)
    (hsign : 0 ≤ r.μ0 ∧ 0 ≤ r.μ1 ∧ 0 ≤ r.μ2 ∧ 0 ≤ r.μ3 ∧ 0 ≤ r.μ4 ∧ 0 ≤ r.μ5 ∧ 0 ≤ r.μ6) :
    0 ≤ dotSum X (debit r) := by
  have hd (t : ℝ) : debit r t = (1/10^7) * (r.μ0*cVal t + r.μ1*fVal t +
      r.μ2*(12*hVal t+(5/12)*jVal t-cVal t) + r.μ3*cubicVal t + r.μ4*seventhVal t +
      r.μ5*(0.65*jVal t-cVal t) + r.μ6*(0.001695/45-hVal t)) := by unfold debit; ring
  unfold dotSum
  simp only [hd, pairSum_mul_left, pairSum_add, pairSum_sub, pairSum_const]
  change 0 ≤ 1 / 10^7 * ((r.μ0:ℝ)*dotSum X cVal+(r.μ1:ℝ)*dotSum X fVal+
    (r.μ2:ℝ)*(12*dotSum X hVal+5/12*dotSum X jVal-dotSum X cVal)+(r.μ3:ℝ)*dotSum X cubicVal+
    (r.μ4:ℝ)*dotSum X seventhVal+(r.μ5:ℝ)*(0.65*dotSum X jVal-dotSum X cVal)+
    (r.μ6:ℝ)*(45*(0.001695/45)-dotSum X hVal))
  rw [sum_h hX, sum_c hX, sum_f hX, sum_j hs, sum_seventh]
  rcases hsign with ⟨s0,s1,s2,s3,s4,s5,s6⟩
  have h0 : 0 ≤ centroidSq X := sq_nonneg _
  have h1 := frameDefect_nonneg X
  have h2 := sub_nonneg.mpr hboost
  have h3 := cubic_row_nonneg hX
  have h4 : 0 ≤ powerGap 7 X / seventhMean := div_nonneg h7 (by norm_num [seventhMean])
  have h5 := sub_nonneg.mpr hcent
  have h6 : 0 ≤ 45*(0.001695/45)-harmonicGap X := by linarith only [hH]
  positivity

def fixedCharge (c : Cell) (r : FixedRow) : Rat :=
  r.columns.foldl (fun s w => s + (((counts c).vertexCounts[w.rootClass]?.getD 0 : Nat):Rat) *
    (((w.weight:Rat)/10^7)^2)/(4*r.a)) 0

/-- Complete the lower fixed row from the harmonic selected-column payment
and the seven physical moment sums used by C8. -/
theorem fixed_target_pos (c : Cell) (hc : c ∈ lowerFixed ++ [.EP5P2]) {X : Cloud}
    (hX : IsConfiguration X) (hs : Separated X) (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (hboost : centroidSq X ≤ 12*harmonicGap X + 5/12*harmonicJ X)
    (hcent : centroidSq X ≤ 0.65*harmonicJ X) (hH : harmonicGap X ≤ 639/377090)
    (h7 : 0 ≤ powerGap 7 X)
    (hpayment : let r := (fixedData c).1; (r.a:ℝ)*(margin c:ℝ)+pairSum (fixedColumnsValue c r X)-
        (fixedCharge c r:ℝ) ≤ (r.a:ℝ)*harmonicGap X) :
    0 < bandTarget (if c = .EP5P2 then 0.14 else 0.216) X := by
  let r := (fixedData c).1
  let prices := (fixedData c).2
  obtain ⟨hcert,_,_⟩ := fixed_registered c hc
  have hpos : 0 < (fixedBalance c r prices : ℝ) := by exact_mod_cast hcert.2.1
  change 0 < ((r.a * margin c + weightedPrices c prices - fixedCharge c r : Rat):ℝ) at hpos
  push_cast at hpos
  have hsums := lower_fixed_price_sum c hc hin
  change (weightedPrices c prices:ℝ) ≤ pairSum (actualFixedPrice c r X) at hsums
  have ht := hcert.1
  change r.target = _ at ht
  have ht' : (r.target:ℝ) = (if c = .EP5P2 then 0.14 else 0.216) := by
    rw [ht]; split_ifs <;> norm_num
  have hdec := debit_nonneg hX hs hboost hcent hH h7 r hcert.2.2.2.1.2.2
  have hp (i j : Fin 10) : actualFixedPrice c r X i j =
      (1-(r.a:ℝ))*hVal (inner ℝ (X i) (X j)) + (r.target:ℝ)*bandVal (inner ℝ (X i) (X j)) +
      fixedColumnsValue c r X i j - debit r (inner ℝ (X i) (X j)) := rfl
  rw [pairSum_congr (fun i j _ => hp i j)] at hsums
  simp only [pairSum_sub, pairSum_add, pairSum_mul_left] at hsums
  change _ ≤ (1-(r.a:ℝ))*dotSum X hVal + (r.target:ℝ)*dotSum X bandVal +
    pairSum (fixedColumnsValue c r X) - dotSum X (debit r) at hsums
  rw [sum_h hX] at hsums
  rw [← ht', band_row_identity]
  change (r.a:ℝ)*(margin c:ℝ)+pairSum (fixedColumnsValue c r X)-(fixedCharge c r:ℝ) ≤
      (r.a:ℝ)*harmonicGap X at hpayment
  nlinarith only [hpos,hsums,hdec,hpayment]
end Riesz10S3.Middle