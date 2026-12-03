import RieszProof.MiddleWindowTerms
import RieszProof.MiddleTransfer

/-! Sum the C9 window prices and their retained harmonic columns over the
45 actual unordered pairs. -/
noncomputable section
namespace Riesz10S3.Middle
open Finset S3N10 S3N10.CellP CellCert Moments CellCert.WindowPoly

def windowAggregate (c : Cell) (w : Window) : ℚ :=
  ((counts c).pairCounts.zip w.lower).foldl (fun s (n,b) => s + (n:ℚ)*((b:ℚ)/10^10)) 0

private def physicalWindowCounts (c : Cell) (w : Window) : Prop :=
  (∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j), windowLower w (c.lab.tyc i j)) = windowAggregate c w

private instance (c : Cell) (w : Window) : Decidable (physicalWindowCounts c w) := by
  unfold physicalWindowCounts; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_physical_counts :
    windowCells.all (fun c => decide (fixedGeometry c) &&
      (windows c).all (fun w => decide (physicalWindowCounts c w))) = true := by
  decide +kernel

theorem window_geometry {c : Cell} (hc : c ∈ windowCells) : fixedGeometry c :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_physical_counts c hc)).1

private theorem window_count_sum {c : Cell} (hc : c ∈ windowCells) {w : Window} (hw : w ∈ windows c) :
    pairSum (fun i j => ((windowLower w (c.lab.tyc i j)):ℝ)) = ((windowAggregate c w):ℝ) := by
  have h := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp all_physical_counts c hc)).2 w hw)
  change _ = windowAggregate c w at h
  simpa only [pairSum, Rat.cast_sum] using congrArg ((↑) : ℚ → ℝ) h

private theorem iv_endpoints {C : Cert} {s : ℕ} {t : ℝ} (hq : 0 < C.q0) (h : InIv C s t) :
    ((edgeInterval C s).1:ℝ) ≤ t ∧ t ≤ ((edgeInterval C s).2:ℝ) := by
  have hq' : (0:ℝ) < C.q0 := by exact_mod_cast hq
  unfold edgeInterval; push_cast
  constructor
  · exact (div_le_iff₀ hq').mpr (by linarith only [h.1])
  · exact (le_div_iff₀ hq').mpr (by linarith only [h.2])

/-- Physical evaluation of one row, retaining the true h' rather than its
bounding endpoint. The column expression uses the same loc as the harmonic certificate. -/
theorem window_cloud_atom {c : Cell} (hc : c ∈ windowCells) {w : Window}
    (hprice : ∀ (tau : Fin c.cert.nt) (u : Bool), Price c w tau u)
    {X : Cloud} (hX : IsConfiguration X) (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.485)
    {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) (wl : (w.lo:ℝ) ≤ y) (wr : y ≤ (w.hi:ℝ))
    (i j : Fin 10) (hij : i < j) :
    0 < middlePrice y (inner ℝ (X i) (X j)) + priceFactor w y * windowAtom c w X i j := by
  let t := inner ℝ (X i) (X j)
  let x := 3*(1+t)
  let tau := c.lab.tyc i j
  have hg := window_geometry hc
  have hgeom := hg.2 i j hij.ne
  have nt : (counts c).pairCounts.length = c.cert.nt := by rw [(counts_bound c).2.2]; simp
  have htau : tau < c.cert.nt := hgeom.1.trans_eq nt
  have bounds := iv_endpoints hg.1 (inIv_of_inCell _ _ _ _ (interval_fits c) X hin i j hij.ne)
  have ccap : t ≤ 0.485 := hcap i j hij
  have h0 : 0 ≤ x := by
    have ht := neg_le_of_abs_le (abs_real_inner_le_norm (X i) (X j))
    rw [hX.1,hX.1,one_mul] at ht; dsimp [x,t]; linarith
  have ht1 : t < 1 := by linarith
  have hrange1 : ((3*(1+(edgeInterval c.cert tau).1):ℚ):ℝ) ≤ x := by
    push_cast; dsimp [x,t,tau]; linarith only [bounds.1]
  have hrange2 : x ≤ ((3*(1+min (edgeInterval c.cert tau).2 (97/200)):ℚ):ℝ) := by
    push_cast
    have hupper : t ≤ min ((edgeInterval c.cert tau).2:ℝ) (97/200) :=
      le_min bounds.2 (by linarith only [ccap])
    dsimp only [x]; linarith only [hupper]
  have hh := physical_of_prices c w tau (hprice ⟨tau,htau⟩ false) (hprice ⟨tau,htau⟩ true)
    wl wr hrange1 hrange2 lo hi h0 (by dsimp [x]; linarith only [ccap])
  have hatom := window_atom_eval c w i j y hg.1 hgeom.2 ht1
  rw [mul_div_assoc, hatom] at hh
  exact hh

theorem window_debit_nonneg {X : Cloud} (hX : IsConfiguration X) (hs : Separated X)
    (hboost : centroidSq X ≤ 12*harmonicGap X+5/12*harmonicJ X) (w : Window) :
    0 ≤ dotSum X (windowDebit w) := by
  unfold dotSum windowDebit
  simp only [pairSum_add,pairSum_sub,pairSum_mul_left]
  change 0 ≤ windowMu w 0 * dotSum X cVal + windowMu w 1 * dotSum X fVal +
    windowMu w 2 * (12*dotSum X hVal + (5/12)*dotSum X jVal - dotSum X cVal) + windowMu w 3 * dotSum X cubicVal
  rw [sum_c hX,sum_f hX,sum_h hX,sum_j hs]
  have hμ (a : ℕ) : 0 ≤ windowMu w a := by unfold windowMu; positivity
  have h0 : 0 ≤ centroidSq X := sq_nonneg _
  have h1 := frameDefect_nonneg X
  have h2 := sub_nonneg.mpr hboost
  have h3 := cubic_row_nonneg hX
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hμ 0) h0) (mul_nonneg (hμ 1) h1))
    (mul_nonneg (hμ 2) h2)) (mul_nonneg (hμ 3) h3)

private theorem window_delta_sum (X : Cloud) :
    pairSum (fun i j => (3*(1+inner ℝ (X i) (X j)))^7 - seventhMean) = powerGap 7 X := by
  rw [pairSum_sub,pairSum_const]
  unfold pairSum powerGap edges Moments.shiftedDot seventhMean
  rw [sum_sigma]
  simp only [filter_lt_eq_Ioi]
  ring

theorem window_atom_sum {c : Cell} (hc : c ∈ windowCells) {w : Window} (hw : w ∈ windows c)
    {X : Cloud} (hX : IsConfiguration X) :
    pairSum (windowAtom c w X) =
      (1-(w.fraction:ℝ))*harmonicGap X + windowSeventh w*powerGap 7 X +
      pairSum (fixedColumnsValue c (columnRow w) X) - (windowAggregate c w:ℝ) -
      dotSum X (windowDebit w) := by
  change pairSum (fun i j => _ + _ + _ - _ - _) = _
  simp only [pairSum_add,pairSum_sub,pairSum_mul_left]
  have hs := sum_h hX
  unfold dotSum at hs ⊢
  have hdelta := window_delta_sum X
  rw [pairSum_sub] at hdelta
  rw [hs, hdelta, window_count_sum hc hw]

def WindowPayment (c : Cell) (w : Window) (X : Cloud) : Prop :=
  (w.fraction:ℝ)*(((margin c):ℝ) + ((reserve c):ℝ)) +
    pairSum (fixedColumnsValue c (columnRow w) X) - (fixedCharge c (columnRow w):ℝ) ≤
      (w.fraction:ℝ)*harmonicGap X

/-- A certified C9 window excludes a non-Petersen weak competitor in its physical cell. -/
theorem window_exclusion {c : Cell} (hc : c ∈ windowCells) {w : Window} (hw : w ∈ windows c)
    (hprice : ∀ (tau : Fin c.cert.nt) (u : Bool), Price c w tau u)
    {X : Cloud} (hX : IsConfiguration X) (hn : ¬Congruent X P)
    (hin : InCell (denominatorFor c) (intervalsFor c) X)
    (hcap : ∀ i j : Fin 10, i < j → inner ℝ (X i) (X j) ≤ 0.485)
    {y : ℝ} (lo : 0.005 ≤ y) (hi : y ≤ 1.7) (wl : (w.lo:ℝ) ≤ y) (wr : y ≤ (w.hi:ℝ))
    (hweak : energy (2*(1+y)) X ≤ energy (2*(1+y)) P) (hpay : WindowPayment c w X) : False := by
  let ρ := priceFactor w y
  let H := harmonicGap X
  let P7 := powerGap 7 X
  have nonneg : 0 ≤ pairSum (fun i j => middlePrice y (inner ℝ (X i) (X j)) + ρ*windowAtom c w X i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j hj => (window_cloud_atom hc hprice hX hin hcap lo hi wl wr i j (mem_filter.mp hj).2).le
  rw [pairSum_add,pairSum_mul_left,window_atom_sum hc hw hX] at nonneg
  have hbud := weak_competitor_budget_of_le305 (by linarith : 1 < 1+y) (by linarith) hX hweak hn
  have hboost := centroid_budget_of_weak_bounds hX (fun i j hij => (hbud.cap i j hij).le)
    hbud.harmonic.le hbud.centroid.le hbud.slack.le (fun e he => (hbud.variance e he).2.le)
  have hdebit := window_debit_nonneg hX (sep_of_weak hbud) hboost w
  obtain ⟨hrpos,hrle,h7⟩ := seventh_payment c hc w hw wl wr
  change 0 < ρ at hrpos
  change ρ ≤ 1 at hrle
  change windowSeventh w * ρ ≤ theta y / 300000 at h7
  have hH : 0 ≤ H := sub_nonneg.mpr (harmonic_endpoint.2.2.2 X hX).1
  have hpow : 0 ≤ P7 := powerGap_nonneg hX.1 7 (by decide)
  have hp : 0 < ((balance c w):ℝ) := by exact_mod_cast row_balance_pos c hc w hw
  change 0 < (((w.fraction*(margin c + reserve c) + windowAggregate c w - fixedCharge c (columnRow w)):ℚ):ℝ) at hp
  push_cast at hp
  unfold WindowPayment at hpay
  have hnorm := normalized_weak lo hi hX hn hweak
  nlinarith only [hnorm, nonneg, mul_nonneg (sub_nonneg.mpr hrle) hH,
    mul_le_mul_of_nonneg_right h7 hpow, mul_nonneg hrpos.le hdebit,
    mul_pos hrpos hp, mul_le_mul_of_nonneg_left hpay hrpos.le]
end Riesz10S3.Middle