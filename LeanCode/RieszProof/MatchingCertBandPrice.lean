import RieszProof.MatchingCertPayment
import RieszProof.MiddleFixedTotals
import Certificates.CellEP2P2P2P2P2.Bound
import RieszProof.WeakCompetitor
import RieszProof.VerifiedPowers
namespace Riesz10S3.MatchingCert
open Finset S3N10 S3N10.CellP N10Cert.EP2P2P2P2P2 Formula Middle CellCert
noncomputable section

private theorem val_mul (x : Fin 3 → ℝ) (a b : Formula) : (a*b).value x = a.value x*b.value x := rfl
private theorem val_sub (x : Fin 3 → ℝ) (a b : Formula) : (a-b).value x = a.value x-b.value x := rfl
private theorem val_add (x : Fin 3 → ℝ) (a b : Formula) : (a+b).value x = a.value x+b.value x := rfl
private theorem val_lit (x : Fin 3 → ℝ) (q : ℚ) : (lit q).value x = q := rfl
private theorem val_nat (x : Fin 3 → ℝ) (n : ℕ) : (OfNat.ofNat n:Formula).value x = n := Rat.cast_natCast n
private theorem val_var (x : Fin 3 → ℝ) (i : Fin 3) : (var i).value x = x i := rfl
private theorem val_pow (x : Fin 3 → ℝ) (p : Formula) : ∀ k, (Formula.power p k).value x = p.value x ^ k
  | 0 => by change ((1:ℚ):ℝ)=_; simp
  | k+1 => by rw [Formula.power,val_mul,val_pow x p k,pow_succ']

theorem price_as_fixed (t : ℝ) (ht : t<1) :
    price t = (1-(eta:ℝ)-12*(mu:ℝ))*hVal t + (mu:ℝ)*cVal t -
      (5*(mu:ℝ)/12)*jVal t + (theta:ℝ)*bandVal t -
      ((beta:ℝ)/5000*seventhMean)*seventhVal t := by
  have h₁ : 1-t ≠ 0 := by linarith
  have h₂ : 23-18*t ≠ 0 := by linarith
  simp only [price,edgeQ,potential,val_sub,val_add,val_mul,val_lit,val_pow,val_var,
    val_nat ![t,0,0] 3,val_nat ![t,0,0] 2,Matrix.cons_val_zero,Matrix.cons_val]
  unfold edgeDenominator hVal cVal jVal bandVal seventhVal seventhMean contactProduct denominator
  norm_num [eta,mu,theta,beta]
  field_simp [h₁,h₂] <;> ring

theorem ordered_price_sum (X : Cloud) :
   ∑ e ∈ orderedEdges, price (dotEdge X e) = dotSum X price := by
  simp only [orderedEdges,sum_filter,Fintype.sum_prod_type,dotSum,pairSum]
  rfl

theorem price_total {X : Cloud} (hX : IsConfiguration X) (hs : Separated X) :
    dotSum X price = (1-(eta:ℝ)-12*(mu:ℝ))*Moments.harmonicGap X + (mu:ℝ)*centroidSq X -
      (5*(mu:ℝ)/12)*harmonicJ X + (theta:ℝ)*dotSum X bandVal -
      ((beta:ℝ)/5000)*Moments.powerGap 7 X := by
  have eq : dotSum X price = (1-(eta:ℝ)-12*(mu:ℝ))*dotSum X hVal + (mu:ℝ)*dotSum X cVal -
      (5*(mu:ℝ)/12)*dotSum X jVal + (theta:ℝ)*dotSum X bandVal -
      ((beta:ℝ)/5000*seventhMean)*dotSum X seventhVal := by
    unfold dotSum
    calc _ = pairSum (fun i j => (1-(eta:ℝ)-12*(mu:ℝ))*hVal (inner ℝ (X i) (X j)) +
          (mu:ℝ)*cVal (inner ℝ (X i) (X j)) -(5*(mu:ℝ)/12)*jVal (inner ℝ (X i) (X j)) +
          (theta:ℝ)*bandVal (inner ℝ (X i) (X j)) -
          ((beta:ℝ)/5000*seventhMean)*seventhVal (inner ℝ (X i) (X j))) :=
      pairSum_congr fun i j hij => price_as_fixed _ (by linarith [hs i j hij.ne])
         _ = _ := by simp only [pairSum_sub,pairSum_add,pairSum_mul_left]
  rw [eq,sum_h hX,sum_c hX,sum_j hs,sum_seventh]
  norm_num [seventhMean]
  ring

theorem matching_in_ivs {X : Cloud} (cell : InCell 100 (ivE 0x4020010080040200100800402) X) :
    ∀ i j : Fin 10, i≠j → InIv cert (lab.tyc i j) (inner ℝ (X i) (X j)) :=
  inIv_of_inCell cert lab 100 _ (by decide +kernel) X cell

theorem matching_tri_bounds {X : Cloud}
    (iv : ∀ i j : Fin 10, i≠j → InIv cert (lab.tyc i j) (inner ℝ (X i) (X j)))
    (cap : ∀ i j : Fin 10, i<j → inner ℝ (X i) (X j) < 0.485) :
    ∀ t ∈ markedTriples, (dotsOf (dotEdge X) t 0 ∈ Set.Icc (-86/100:ℝ) (-78/100)) ∧
      (dotsOf (dotEdge X) t 1 ∈ Set.Icc (-78/100:ℝ) (485/1000)) ∧
      (dotsOf (dotEdge X) t 2 ∈ Set.Icc (-78/100:ℝ) (485/1000)) := by
  have cap' (i j : Fin 10) (h : i≠j) : dotProduct X i j < 0.485 := by
    rcases lt_or_gt_of_ne h with l | l
    · exact cap i j l
    · rw [dot_comm]; exact cap j i l
  intro t ht
  obtain ⟨hz,hu,hv⟩ := marked_dots X t ht
  obtain ⟨_,_,rb,ro,bo,trb,_,tro,tbo,_,_,_⟩ := marked_roles t ht
  have z := iv _ _ rb
  have u := iv _ _ ro
  have v := iv _ _ bo
  rw [trb] at z
  rw [tro] at u
  rw [tbo] at v
  rw [hz,hu,hv]
  norm_num [S3N10.InIv,cert,Cert.iv,nthD] at z u v
  unfold dotProduct at *
  exact ⟨⟨by linarith [z.1],by linarith [z.2]⟩,⟨by linarith [u.1],by linarith [cap' _ _ ro]⟩,
    ⟨by linarith [v.1],by linarith [cap' _ _ bo]⟩⟩


end
end Riesz10S3.MatchingCert
