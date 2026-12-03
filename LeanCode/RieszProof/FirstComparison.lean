import RieszProof.Hermite
import RieszProof.MomentsCloud
import RieszProof.Reference

noncomputable section
namespace Riesz10S3.Moments

/-- The coordinate for which the double interpolation nodes are -1 and 0. -/
def poleCoordinate (x : ℝ) := (2*x-7)/5

private theorem pole_relation (p x : ℝ) (hx : x < 6) :
    2^p * Hermite.error (Hermite.poleJet (p-1)) (poleCoordinate x) =
      (1-poleCoordinate x) * (f p x - interp p x) := by
  let z := poleCoordinate x
  have hd : 0 < 1-z := by dsimp [z,poleCoordinate]; linarith
  have h2 : 0 < (2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hf : f p x = 2^p * (1-z)^(-p) := by
    rw [f, Real.rpow_neg hd.le, ← Real.inv_rpow hd.le,
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (inv_nonneg.mpr hd.le)]
    congr 1
    rw [show 1-z = 2*(6-x)/5 by dsimp [z,poleCoordinate]; ring]
    field_simp [show 6-x ≠ 0 by linarith] <;> ring
  have hZ : (Hermite.poleJet (p-1)).val z = (1-z)^(-p)*(1-z) := by
    change (1-z)^(-(p-1)) = _
    rw [show -(p-1) = -p+1 by ring, Real.rpow_add hd, Real.rpow_one]
  have hz₀ : (Hermite.poleJet (p-1)).val 0 = 1 := by
    change (1-(0:ℝ))^(-(p-1)) = 1
    simp
  have hz₁ : (Hermite.poleJet (p-1)).val (-1) = 2 / 2^p := by
    change (1-(-1:ℝ))^(-(p-1)) = _
    rw [show (1-(-1:ℝ)) = 2 by norm_num, show -(p-1) = -p+1 by ring,
      Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
    ring
  have hd₀ : (Hermite.poleJet (p-1)).d₁ 0 = p-1 := by
    change (p-1)*(1-(0:ℝ))^(-(p-1+1)) = _
    simp
  have hd₁ : (Hermite.poleJet (p-1)).d₁ (-1) = (p-1)/2^p := by
    change (p-1)*(1-(-1:ℝ))^(-(p-1+1)) = _
    rw [show (1-(-1:ℝ)) = 2 by norm_num, show p-1+1 = p by ring,
      Real.rpow_neg (by norm_num), div_eq_mul_inv]
  change 2^p * Hermite.error _ z = (1-z)*_
  rw [Hermite.error_eq, hZ, hz₀, hz₁, hd₀, hd₁, hf]
  dsimp [interp,v,U,D,z,poleCoordinate]
  field_simp [h2.ne', show 6-x ≠ 0 by linarith]
  ring

/-- Pointwise lower bound for the Hermite interpolation error on the physical support. -/
theorem first_remainder {p x : ℝ} (hp : 1 < p) (hl : 0 ≤ x) (hx : x < 6) :
    (2^p * Hermite.fourthFactor (p-1) / 24) * (5/8:ℝ)^(p-1) * j x ≤ f p x - interp p x := by
  let z := poleCoordinate x
  have hz₀ : -(7/5) ≤ z := by dsimp [z,poleCoordinate]; linarith
  have hz : z < 1 := by dsimp [z,poleCoordinate]; linarith
  have hd : 0 < 1-z := sub_pos.mpr hz
  have hn : 0 < Hermite.fourthFactor (p-1) := by unfold Hermite.fourthFactor; positivity
  have hj : (1-z)*j x =
      (z^2*(z+1)^2)*(1/(4*(1-z)))/((3+1/(1-z))/5) := by
    have hpole : 1-z = 2*(6-x)/5 := by dsimp [z,poleCoordinate]; ring
    rw [hpole]
    unfold j L
    dsimp [z,poleCoordinate]
    field_simp [show 6-x ≠ 0 by linarith, show 41-6*x ≠ 0 by linarith,
      show 3*(2*(6-x))+5 ≠ 0 by linarith] <;> ring_nf
    field_simp [show 41-x*6 ≠ 0 by linarith] <;> ring
  have q := Hermite.quantitative_error (sub_pos.mpr hp) hz₀ hz
  rw [← hj] at q
  have q' := mul_le_mul_of_nonneg_left q
    (by positivity : 0 ≤ 2^p * Hermite.fourthFactor (p-1)/24)
  apply le_of_mul_le_mul_left (a := 1-z) _ hd
  calc
    _ = 2^p * Hermite.fourthFactor (p-1)/24 * ((1-z)*j x*(5/8:ℝ)^(p-1)) := by ring
    _ ≤ _ := q'
    _ = 2^p * Hermite.error (Hermite.poleJet (p-1)) z := by field_simp [hn.ne']
    _ = _ := pole_relation p x hx

private theorem interp_moments {X : Cloud} (hX : IsConfiguration X) :
    (∑ e ∈ edges, v (shiftedDot X e)) = 30 + (3/5)*centroidSq X ∧
    (∑ e ∈ edges, (v (shiftedDot X e))^2) = 30 + (24/25)*centroidSq X + (18/25)*frameDefect X := by
  let t (e : EdgeIndex) := inner ℝ (X e.1) (X e.2)
  have ht : ∑ e ∈ edges, t e = (centroidSq X-10)/2 := by
    simpa only [edges, Finset.sum_sigma, t] using sum_pair_inner hX
  have ht₂ : ∑ e ∈ edges, (t e)^2 = (frameDefect X+15)/2 := by
    simpa only [edges, Finset.sum_sigma, t] using sum_pair_inner_sq hX
  have hv (e : EdgeIndex) : v (shiftedDot X e) = 4/5 + (6/5)*t e := by
    unfold v shiftedDot t
    ring
  have hv₂ (e : EdgeIndex) : (v (shiftedDot X e))^2 = 16/25 + 48/25*t e + 36/25*(t e)^2 := by
    rw [hv]
    ring
  constructor
  · simp only [hv, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, edges_card,
      ht, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · simp only [hv₂, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, edges_card,
      ht, ht₂, nsmul_eq_mul, Nat.cast_ofNat]
    ring

private theorem interp_sum (p : ℝ) (hp : 1 < p) {X : Cloud} (hX : IsConfiguration X) :
    (∑ e ∈ edges, interp p (shiftedDot X e)) - 15 - 30*2^p =
      (10/3)*D p*(harmonicGap X-firstA p*frameDefect X-firstB p*centroidSq X) := by
  obtain ⟨hv,hv₂⟩ := interp_moments hX
  have hh := energy_eq_pair_sum 1 hX
  norm_num [f] at hh
  have hbase : ∑ e ∈ edges, 5/(6-shiftedDot X e) = 75+(10/3)*harmonicGap X := by
    unfold harmonicGap
    linarith
  have hD := (D_pos hp).ne'
  simp only [interp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.mul_sum, edges_card, nsmul_eq_mul, Nat.cast_ofNat, hv, hv₂, hbase, firstA, firstB]
  field_simp [hD]
  unfold D U
  ring

/-- A3, before converting the dimensionless excess back to energy. -/
theorem first_gap_bound {p : ℝ} (hp : 1 < p) {X : Cloud} (hX : IsConfiguration X) :
    (10/3)*D p * (harmonicGap X-firstA p*frameDefect X-firstB p*centroidSq X +
      firstL p * ∑ e ∈ edges, j (shiftedDot X e)) ≤ gap p X := by
  have sums := Finset.sum_le_sum (s := edges) (fun e he => first_remainder hp
    (show 0 ≤ shiftedDot X e by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm (X e.1) (X e.2))
      rw [hX.1, hX.1, one_mul] at h
      unfold shiftedDot
      linarith only [h]) (shiftedDot_lt_six hX he))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at sums
  have hcoeff : (10/3)*D p * firstL p = (2^p * Hermite.fourthFactor (p-1)/24) * (5/8:ℝ)^(p-1) := by
    unfold firstL Hermite.fourthFactor
    field_simp [(D_pos hp).ne']
    ring
  unfold gap
  rw [mul_add, ← mul_assoc, hcoeff]
  linarith only [sums, interp_sum p hp hX]

/-- The normalized energy inequality in Blueprint A3. -/
theorem first_comparison {p : ℝ} (hp : 1 < p) {X : Cloud} (hX : IsConfiguration X) :
    harmonicGap X - firstA p*frameDefect X - firstB p*centroidSq X +
      firstL p * ∑ e ∈ edges, j (shiftedDot X e) ≤
      (energy (2*p) X - energy (2*p) P) / ((3/10:ℝ)^(p-1)*D p) := by
  have hsum := first_gap_bound hp hX
  have href : energy (2*p) P = (3/10:ℝ)^p*(15+30*2^p) := by
    rw [energy_P, show -(2*p)/2 = -p by ring, Real.rpow_neg_eq_inv_rpow,
      Real.rpow_neg_eq_inv_rpow, show (10/3 : ℝ)⁻¹ = 3/10 by norm_num,
      show (5/3 : ℝ)⁻¹ = 3/10*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    ring
  rw [energy_eq_pair_sum p hX, href]
  apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (D_pos hp))).2
  rw [Real.rpow_sub_one (by norm_num : (3/10:ℝ) ≠ 0)]
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3/10) p).le
  unfold gap at hscaled
  linarith only [hscaled]

end Riesz10S3.Moments
