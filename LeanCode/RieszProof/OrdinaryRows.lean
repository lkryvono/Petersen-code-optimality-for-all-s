import RieszProof.OrdinaryPhysicalData

noncomputable section
namespace Riesz10S3.Ordinary
open Finset S3N10 CellCert

private def term (v a b : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => term v b (2*v*b-a) n

private theorem nthD_get {α : Type} (d : α) (l : List α) (i : ℕ) : nthD d l i = l[i]?.getD d := by
  induction l generalizing i with
  | nil => simp [nthD]
  | cons a l ih => cases i <;> simp [nthD,ih]

private theorem lincomb_cheb (v : ℝ) : ∀ (n : ℕ) (cs : List ℤ) (a b p q : ℝ),
    lincombGo (algR ℝ) cs (chebGo (algR ℝ) (2*v) n a b) p q =
      p-q + ∑ k ∈ Finset.range n, ((nthD 0 cs k : ℤ) : ℝ)*term v a b k
  | 0, cs, a, b, p, q => by cases cs <;> simp [lincombGo,chebGo]
  | n+1, [], a, b, p, q => by simp [lincombGo,nthD]
  | n+1, d::cs, a, b, p, q => by
    rw [Finset.sum_range_succ']
    cases d <;> simp only [chebGo,lincombGo,lincomb_cheb,algR_add,algR_sub,algR_mul,algR_nat,nthD,term]
    all_goals norm_num
    all_goals ring

private theorem simple_cheb (v : ℝ) (cs : List ℤ) (a b : ℝ) :
    chebAcc v a b cs = ∑ k ∈ Finset.range cs.length, ((nthD 0 cs k : ℤ) : ℝ) * term v a b k := by
  induction cs generalizing a b with
  | nil => simp [chebAcc]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [chebAcc,ih,nthD,term]
    ring

private theorem sum_extend (f : ℕ → ℝ) {n m : ℕ} (hn : n ≤ m) :
    (∑ k ∈ range n, f k) = ∑ k ∈ range m, if k < n then f k else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

private theorem value_expansion (C : Cert) (col : Column) (ty : ℕ) (u : ℝ) :
    value C col ty u = (∑ k ∈ range (2*C.K+1), ((nthD 0 (nthD [] col ty) k : ℤ) : ℝ) *
       term (2*loc C ty u-1) 1 (2*loc C ty u-1) k)/2^40 := by
  have hv : (varR C ty u).T = chebGo (algR ℝ) (2*(2*loc C ty u-1)) (2*C.K+1) 1 (2*loc C ty u-1) := by
    unfold varR mkVar cheb
    simp only [algR_sub,algR_mul,algR_nat,Nat.cast_ofNat,Nat.cast_one]
    rw [show 4*loc C ty u-2 = 2*(2*loc C ty u-1) by ring]
  rw [value, hv, lincomb,lincomb_cheb]
  simp

private theorem recorded_cost (c : Cell) (r : FixedRow) :
    charge c.cert c.lab (weights r) r.a = (sourceCost c r : ℝ) := by
  simp [charge,sourceCost, weights]

private def edgeBasis (c : Cell) (X : Cloud) (i j : Fin 10) (d : ℕ) : ℝ :=
  let v := 2*loc c.cert (c.lab.tyc i j) (inner ℝ (X i) (X j))-1
  term v 1 v d

private theorem paid_expansion (c : Cell) (r : FixedRow) (X : Cloud) (i j : Fin 10) :
    paidEdge c.cert c.lab X (weights r) i j =
      (∑ d ∈ range (max 11 (2*c.cert.K+1)), (sourceCoefficient c r i j d : ℝ)*edgeBasis c X i j d) /
      (10^7*2^40) := by
  let cs (k : colId c.cert c.lab i) := nthD [] (columns c.cert (c.lab.cl i))[k] (c.lab.tyc i j)
  let wt (k : colId c.cert c.lab i) := addressed r.columns (c.lab.cl i) k
  have shrink : (∑ d ∈ range (max 11 (2*c.cert.K+1)), (sourceCoefficient c r i j d : ℝ)*edgeBasis c X i j d) =
      ∑ d ∈ range (2*c.cert.K+1), (∑ k : colId c.cert c.lab i,
        (wt k : ℝ)*((nthD 0 (cs k) d : ℤ) : ℝ)) * edgeBasis c X i j d := by
    rw [sum_extend _ (le_max_right 11 (2*c.cert.K+1))]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d < 2*c.cert.K+1 <;> simp [sourceCoefficient,hd,cs,wt]
  rw [shrink]
  simp only [paidEdge,weights,value_expansion,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
  dsimp only [cs, wt, edgeBasis]
  ring

private theorem combined_expansion (c : Cell) (r : FixedRow) (X : Cloud) (i j : Fin 10) :
    Middle.fixedColumnsValue c r X i j =
    (∑ d ∈ range (max 11 (2*c.cert.K+1)),
      (if d < 11 then (combined c.cert r (c.lab.tyc i j) d : ℝ) else 0) * edgeBasis c X i j d) /
      (10^7*2^40) := by
  unfold Middle.fixedColumnsValue chebSeries
  rw [simple_cheb,List.length_map,List.length_range]
  congr 1
  rw [sum_extend _ (le_max_left 11 (2*c.cert.K+1))]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d < 11
  · simp [hd,nthD_get,edgeBasis]
  · simp [hd]

theorem edge_binding (c : Cell) (r : FixedRow) (ok : PhysicalRowOK c r) (X : Cloud)
    {i j : Fin 10} (hij : i < j) :
    paidEdge c.cert c.lab X (weights r) i j + paidEdge c.cert c.lab X (weights r) j i =
      Middle.fixedColumnsValue c r X i j := by
  have sym (d : ℕ) : edgeBasis c X j i d = edgeBasis c X i j d := by
    simp only [edgeBasis,(ok.2 i j hij).1,real_inner_comm (X j) (X i)]
  rw [paid_expansion,paid_expansion,combined_expansion,← add_div]
  simp_rw [sym]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← add_mul, ← Int.cast_add, (ok.2 i j hij).2 ⟨d,mem_range.mp hd⟩]
  by_cases hd : d < 11 <;> simp [hd]

private theorem registeredSource : ∀ c : Cell, certOk c.cert = true ∧
    ∀ q, q < c.cert.pats.length → SlackHolds c.cert (c.cert.pat q)
  | .EC10 => ⟨N10Cert.EC10.cert_ok,N10Cert.EC10.slack_all⟩
  | .EC4 => ⟨N10Cert.EC4.cert_ok,N10Cert.EC4.slack_all⟩
  | .EC4C4 => ⟨N10Cert.EC4C4.cert_ok,N10Cert.EC4C4.slack_all⟩
  | .EC4C4P2 => ⟨N10Cert.EC4C4P2.cert_ok,N10Cert.EC4C4P2.slack_all⟩
  | .EC4P2 => ⟨N10Cert.EC4P2.cert_ok,N10Cert.EC4P2.slack_all⟩
  | .EC4P2P2 => ⟨N10Cert.EC4P2P2.cert_ok,N10Cert.EC4P2P2.slack_all⟩
  | .EC4P2P2P2 => ⟨N10Cert.EC4P2P2P2.cert_ok,N10Cert.EC4P2P2P2.slack_all⟩
  | .EC4P3 => ⟨N10Cert.EC4P3.cert_ok,N10Cert.EC4P3.slack_all⟩
  | .EC4P3P2 => ⟨N10Cert.EC4P3P2.cert_ok,N10Cert.EC4P3P2.slack_all⟩
  | .EC4P3P3 => ⟨N10Cert.EC4P3P3.cert_ok,N10Cert.EC4P3P3.slack_all⟩
  | .EC4P4 => ⟨N10Cert.EC4P4.cert_ok,N10Cert.EC4P4.slack_all⟩
  | .EC4P4P2 => ⟨N10Cert.EC4P4P2.cert_ok,N10Cert.EC4P4P2.slack_all⟩
  | .EC4P5 => ⟨N10Cert.EC4P5.cert_ok,N10Cert.EC4P5.slack_all⟩
  | .EC4P6 => ⟨N10Cert.EC4P6.cert_ok,N10Cert.EC4P6.slack_all⟩
  | .EC5 => ⟨N10Cert.EC5.cert_ok,N10Cert.EC5.slack_all⟩
  | .EC5C4 => ⟨N10Cert.EC5C4.cert_ok,N10Cert.EC5C4.slack_all⟩
  | .EC5P2 => ⟨N10Cert.EC5P2.cert_ok,N10Cert.EC5P2.slack_all⟩
  | .EC5P2P2 => ⟨N10Cert.EC5P2P2.cert_ok,N10Cert.EC5P2P2.slack_all⟩
  | .EC5P3 => ⟨N10Cert.EC5P3.cert_ok,N10Cert.EC5P3.slack_all⟩
  | .EC5P3P2 => ⟨N10Cert.EC5P3P2.cert_ok,N10Cert.EC5P3P2.slack_all⟩
  | .EC5P4 => ⟨N10Cert.EC5P4.cert_ok,N10Cert.EC5P4.slack_all⟩
  | .EC5P5 => ⟨N10Cert.EC5P5.cert_ok,N10Cert.EC5P5.slack_all⟩
  | .EC6 => ⟨N10Cert.EC6.cert_ok,N10Cert.EC6.slack_all⟩
  | .EC6C4 => ⟨N10Cert.EC6C4.cert_ok,N10Cert.EC6C4.slack_all⟩
  | .EC6P2 => ⟨N10Cert.EC6P2.cert_ok,N10Cert.EC6P2.slack_all⟩
  | .EC6P2P2 => ⟨N10Cert.EC6P2P2.cert_ok,N10Cert.EC6P2P2.slack_all⟩
  | .EC6P3 => ⟨N10Cert.EC6P3.cert_ok,N10Cert.EC6P3.slack_all⟩
  | .EC6P4 => ⟨N10Cert.EC6P4.cert_ok,N10Cert.EC6P4.slack_all⟩
  | .EC7 => ⟨N10Cert.EC7.cert_ok,N10Cert.EC7.slack_all⟩
  | .EC7P2 => ⟨N10Cert.EC7P2.cert_ok,N10Cert.EC7P2.slack_all⟩
  | .EC7P3 => ⟨N10Cert.EC7P3.cert_ok,N10Cert.EC7P3.slack_all⟩
  | .EC8 => ⟨N10Cert.EC8.cert_ok,N10Cert.EC8.slack_all⟩
  | .EC8P2 => ⟨N10Cert.EC8P2.cert_ok,N10Cert.EC8P2.slack_all⟩
  | .EC9 => ⟨N10Cert.EC9.cert_ok,N10Cert.EC9.slack_all⟩
  | .EP10 => ⟨N10Cert.EP10.cert_ok,N10Cert.EP10.slack_all⟩
  | .EP2 => ⟨N10Cert.EP2.cert_ok,N10Cert.EP2.slack_all⟩
  | .EP2P2 => ⟨N10Cert.EP2P2.cert_ok,N10Cert.EP2P2.slack_all⟩
  | .EP2P2P2 => ⟨N10Cert.EP2P2P2.cert_ok,N10Cert.EP2P2P2.slack_all⟩
  | .EP2P2P2P2 => ⟨N10Cert.EP2P2P2P2.cert_ok,N10Cert.EP2P2P2P2.slack_all⟩
  | .EP2P2P2P2P2 => ⟨N10Cert.EP2P2P2P2P2.cert_ok,N10Cert.EP2P2P2P2P2.slack_all⟩
  | .EP3 => ⟨N10Cert.EP3.cert_ok,N10Cert.EP3.slack_all⟩
  | .EP3P2 => ⟨N10Cert.EP3P2.cert_ok,N10Cert.EP3P2.slack_all⟩
  | .EP3P2P2 => ⟨N10Cert.EP3P2P2.cert_ok,N10Cert.EP3P2P2.slack_all⟩
  | .EP3P2P2P2 => ⟨N10Cert.EP3P2P2P2.cert_ok,N10Cert.EP3P2P2P2.slack_all⟩
  | .EP3P3 => ⟨N10Cert.EP3P3.cert_ok,N10Cert.EP3P3.slack_all⟩
  | .EP3P3P2 => ⟨N10Cert.EP3P3P2.cert_ok,N10Cert.EP3P3P2.slack_all⟩
  | .EP3P3P2P2 => ⟨N10Cert.EP3P3P2P2.cert_ok,N10Cert.EP3P3P2P2.slack_all⟩
  | .EP3P3P3 => ⟨N10Cert.EP3P3P3.cert_ok,N10Cert.EP3P3P3.slack_all⟩
  | .EP4 => ⟨N10Cert.EP4.cert_ok,N10Cert.EP4.slack_all⟩
  | .EP4P2 => ⟨N10Cert.EP4P2.cert_ok,N10Cert.EP4P2.slack_all⟩
  | .EP4P2P2 => ⟨N10Cert.EP4P2P2.cert_ok,N10Cert.EP4P2P2.slack_all⟩
  | .EP4P2P2P2 => ⟨N10Cert.EP4P2P2P2.cert_ok,N10Cert.EP4P2P2P2.slack_all⟩
  | .EP4P3 => ⟨N10Cert.EP4P3.cert_ok,N10Cert.EP4P3.slack_all⟩
  | .EP4P3P2 => ⟨N10Cert.EP4P3P2.cert_ok,N10Cert.EP4P3P2.slack_all⟩
  | .EP4P3P3 => ⟨N10Cert.EP4P3P3.cert_ok,N10Cert.EP4P3P3.slack_all⟩
  | .EP4P4 => ⟨N10Cert.EP4P4.cert_ok,N10Cert.EP4P4.slack_all⟩
  | .EP4P4P2 => ⟨N10Cert.EP4P4P2.cert_ok,N10Cert.EP4P4P2.slack_all⟩
  | .EP5 => ⟨N10Cert.EP5.cert_ok,N10Cert.EP5.slack_all⟩
  | .EP5P2 => ⟨N10Cert.EP5P2.cert_ok,N10Cert.EP5P2.slack_all⟩
  | .EP5P2P2 => ⟨N10Cert.EP5P2P2.cert_ok,N10Cert.EP5P2P2.slack_all⟩
  | .EP5P3 => ⟨N10Cert.EP5P3.cert_ok,N10Cert.EP5P3.slack_all⟩
  | .EP5P3P2 => ⟨N10Cert.EP5P3P2.cert_ok,N10Cert.EP5P3P2.slack_all⟩
  | .EP5P4 => ⟨N10Cert.EP5P4.cert_ok,N10Cert.EP5P4.slack_all⟩
  | .EP5P5 => ⟨N10Cert.EP5P5.cert_ok,N10Cert.EP5P5.slack_all⟩
  | .EP6 => ⟨N10Cert.EP6.cert_ok,N10Cert.EP6.slack_all⟩
  | .EP6P2 => ⟨N10Cert.EP6P2.cert_ok,N10Cert.EP6P2.slack_all⟩
  | .EP6P2P2 => ⟨N10Cert.EP6P2P2.cert_ok,N10Cert.EP6P2P2.slack_all⟩
  | .EP6P3 => ⟨N10Cert.EP6P3.cert_ok,N10Cert.EP6P3.slack_all⟩
  | .EP6P4 => ⟨N10Cert.EP6P4.cert_ok,N10Cert.EP6P4.slack_all⟩
  | .EP7 => ⟨N10Cert.EP7.cert_ok,N10Cert.EP7.slack_all⟩
  | .EP7P2 => ⟨N10Cert.EP7P2.cert_ok,N10Cert.EP7P2.slack_all⟩
  | .EP7P3 => ⟨N10Cert.EP7P3.cert_ok,N10Cert.EP7P3.slack_all⟩
  | .EP8 => ⟨N10Cert.EP8.cert_ok,N10Cert.EP8.slack_all⟩
  | .EP8P2 => ⟨N10Cert.EP8P2.cert_ok,N10Cert.EP8P2.slack_all⟩
  | .EP9 => ⟨N10Cert.EP9.cert_ok,N10Cert.EP9.slack_all⟩
  | .K13 => ⟨N10Cert.K13.cert_ok,N10Cert.K13.slack_all⟩
  | .P => ⟨N10Cert.P.cert_ok,N10Cert.P.slack_all⟩
  | .Q => ⟨N10Cert.Q.cert_ok,N10Cert.Q.slack_all⟩
  | .S0 => ⟨N10Cert.S0.cert_ok,N10Cert.S0.slack_all⟩
  | .S1 => ⟨N10Cert.S1.cert_ok,N10Cert.S1.slack_all⟩
  | .S2 => ⟨N10Cert.S2.cert_ok,N10Cert.S2.slack_all⟩
  | .X => ⟨N10Cert.X.cert_ok,N10Cert.X.slack_all⟩

private theorem registered_margin (c : Cell) : certificateMargin c.cert c.lab = (margin c : ℝ) := by
  unfold certificateMargin margin
  push_cast
  rw [(counts_bound c).1]

/-- Price bound before paying any additional lower bound for triangle slacks. -/
theorem physical_payment (c : Cell) (hc : c ∈ noncore) (r : FixedRow) (ok : PhysicalRowOK c r)
    (ha : 0 < (r.a:ℝ)) (X : Cloud) (hX : IsConfiguration X) {δ : ℝ}
    (hslack : 6*δ ≤ CAP.Wsos.dsum3 (HarmonicRetained.triangleSlack c.cert c.lab X)) :
    (r.a:ℝ)*((margin c:ℝ)+δ) + S3N10.CellP.pairSum (Middle.fixedColumnsValue c r X) -
       (columnCost c r : ℝ) ≤ (r.a:ℝ)*Moments.harmonicGap X := by
  have hp := cell_price_bound c.cert c.lab (registeredSource c).1 (labels_valid c)
    X hX (weights r) ha hslack (fun i j _ => by
      rw [penR_zero _ (noncore_penalty c hc)])
  rw [registered_margin, recorded_cost,ok.1] at hp
  have hedge : (∑ e ∈ Moments.edges, (paidEdge c.cert c.lab X (weights r) e.1 e.2 +
      paidEdge c.cert c.lab X (weights r) e.2 e.1)) = CellP.pairSum (Middle.fixedColumnsValue c r X) := by
    simp only [Moments.edges,Finset.sum_sigma,CellP.pairSum,Finset.filter_lt_eq_Ioi]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => edge_binding c r ok X (mem_Ioi.mp hj)
  rw [hedge] at hp
  nlinarith only [hp]

/-- No additional positive slack is needed when the original geometric
interval and harmonic pattern certificates are available. -/
theorem zero_slack (c : Cell) (X : Cloud) (hX : IsConfiguration X)
    (hin : InCell (denominatorFor c) (intervalsFor c) X) :
    0 ≤ CAP.Wsos.dsum3 (HarmonicRetained.triangleSlack c.cert c.lab X) := by
  have h := (HarmonicRetained.cell_terms_nonnegative c.cert c.lab (registeredSource c).1
    (labels_valid c) (registeredSource c).2 X hX.1 (inIv_of_inCell _ _ _ _ (interval_fits c) X hin)).2
  apply CAP.ThreePoint.sum3_nonneg (fun i j k => ?_)
  by_cases hd : CAP.ThreePoint.Distinct3 i j k <;> simp [hd,h i j k]

#print axioms physical_payment
#print axioms zero_slack

end Riesz10S3.Ordinary