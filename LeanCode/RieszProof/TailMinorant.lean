import RieszProof.TailCoefficients
import RieszProof.TailRolle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Riesz10S3.Tail
open Set Filter Real Topology

/-- The non-affine part of the third derivative after division by x^(k-3);
constant positive factors are omitted. -/
def curvature (m n x : ℝ) : ℝ := exp (-(m * log x + n * log (6-x)))

private theorem strictConvex_curvature {m n : ℝ} (hm : 0 ≤ m) (hn : 0 < n) :
    StrictConvexOn ℝ (Ioo 0 6) (curvature m n) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hlog := strictConcaveOn_log_Ioi.2 hx.1 hy.1 hxy ha hb hab
  have hlog' := strictConcaveOn_log_Ioi.2
    (show (6-x : ℝ) ∈ Ioi 0 from sub_pos.mpr hx.2)
    (show (6-y : ℝ) ∈ Ioi 0 from sub_pos.mpr hy.2)
    (show 6 - x ≠ 6 - y by intro h; exact hxy (by linarith)) ha hb hab
  simp only [smul_eq_mul] at hlog hlog' ⊢
  rw [show a * (6-x) + b * (6-y) = 6 - (a*x+b*y) by nlinarith only [hab]] at hlog'
  let L := fun x : ℝ => -(m * log x + n * log (6-x))
  have hL : L (a*x+b*y) < a * L x + b * L y := by
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_left hlog.le hm, mul_lt_mul_of_pos_left hlog' hn]
  exact (exp_lt_exp.mpr hL).trans_le (convexOn_exp.2 (mem_univ (L x)) (mem_univ (L y)) ha.le hb.le hab)

/-- After subtracting an affine function from the positive curvature term
there cannot be three distinct zeros. The positive scaling factor can
depend on x outside the normalized quotient. -/
theorem noThree_curvature {g : ℝ → ℝ} {m n A B C : ℝ} (hm : 0 ≤ m) (hn : 0 < n) (hA : 0 < A)
    (he : ∀ x ∈ Ioo 0 6, g x = 0 → A * curvature m n x = B + C * x) : NoThree g := by
  intro a b c ha hab hbc hc za zb zc
  have ha' : a ∈ Ioo 0 6 := ⟨ha, by linarith⟩
  have hb' : b ∈ Ioo 0 6 := ⟨by linarith, by linarith⟩
  have hc' : c ∈ Ioo 0 6 := ⟨by linarith, hc⟩
  have h := (strictConvex_curvature hm hn).slope_strict_mono_adjacent ha' hc' hab hbc
  have h' := (div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)).mp h
  have e1 := he a ha' za
  have e2 := he b hb' zb
  have e3 := he c hc' zc
  have hcross := mul_lt_mul_of_pos_left h' hA
  apply hcross.ne
  linear_combination (b-c) * e1 + (c-a) * e2 + (a-b) * e3

/-- A real power of 6-x together with a quadratic and two consecutive
monomials. This family is closed under differentiation for positive k. -/
private structure Jet where
  c : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  h : ℝ

private def Jet.val (J : Jet) (k : ℕ) (x : ℝ) : ℝ :=
  J.c * (6-x) ^ J.z + J.a + J.b*x + J.d*x^2 + J.e*x^k + J.h*x^(k+1)

private def Jet.next (J : Jet) (k : ℕ) : Jet :=
  ⟨-J.c*J.z, J.z-1, J.b, 2*J.d, 0, J.e*(k+1 : ℝ), J.h*(k+2 : ℝ)⟩

private theorem Jet.hasDeriv (J : Jet) (k : ℕ) {x : ℝ} (hx : x < 6) :
    HasDerivAt (J.val (k+1)) ((J.next k).val k x) x := by
  have hg := (((hasDerivAt_const x (6 : ℝ)).sub (hasDerivAt_id x)).rpow_const
    (p := J.z) (Or.inl (show 6-x ≠ 0 by linarith))).const_mul J.c
  apply (((((hg.add_const J.a).add ((hasDerivAt_id x).const_mul J.b)).add
    ((hasDerivAt_pow 2 x).const_mul J.d)).add ((hasDerivAt_pow (k+1) x).const_mul J.e)).add
    ((hasDerivAt_pow (k+1+1) x).const_mul J.h)).congr_deriv
  simp [Jet.next, Jet.val]
  ring

private theorem Jet.deriv_eq (J : Jet) (k : ℕ) :
    EqOn (deriv (J.val (k+1))) ((J.next k).val k) (Iio 6) :=
  fun _ hx => (J.hasDeriv k hx).deriv

private theorem Jet.cont (J : Jet) (k : ℕ) : ContinuousOn (J.val k) (Ico 0 6) := by
  intro x hx
  unfold Jet.val
  fun_prop (disch := first | exact Or.inl (show 6-x ≠ 0 by linarith [hx.2]) | linarith [hx.2])

private theorem curvature_identity (m : ℕ) (n x : ℝ) (hx : 0 < x) (h6 : x < 6) :
    curvature (m : ℝ) (-n) x * x ^ m = (6-x) ^ n := by
  rw [curvature, ← rpow_natCast, rpow_def_of_pos hx, rpow_def_of_pos (sub_pos.mpr h6), ← exp_add]
  congr 1
  ring

private theorem jet_sign (J : Jet) (m : ℕ) (hC : 0 < J.c) (hZ : J.z < 0)
    (z0 : J.val (m+3) 0 = 0) (z1 : J.val (m+3) 1 = 0) (zr : J.val (m+3) (7/2) = 0)
    (d1 : deriv (J.val (m+3)) 1 = 0) (dr : deriv (J.val (m+3)) (7/2) = 0)
    (hp : ∃ x ∈ Ioo (7/2) 6, 0 < J.val (m+3) x) :
    ∀ x ∈ Ico 0 6, 0 ≤ J.val (m+3) x ∧ (J.val (m+3) x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 7/2) := by
  let J₁ := J.next (m+2)
  let J₂ := J₁.next (m+1)
  let J₃ := J₂.next m
  have h1 : EqOn (deriv (J.val (m+3))) (J₁.val (m+2)) (Iio 6) := J.deriv_eq (m+2)
  have h2 := (h1.deriv isOpen_Iio).trans (J₁.deriv_eq (m+1))
  have h3 := (h2.deriv isOpen_Iio).trans (J₂.deriv_eq m)
  have hdom : Ico (0:ℝ) 6 ⊆ Iio 6 := fun _ hx => hx.2
  refine sign_from_contacts (J.cont _) ((J₁.cont _).congr (fun _ hx => h1 (hdom hx)))
    ((J₂.cont _).congr (fun _ hx => h2 (hdom hx))) ?_ z0 z1 zr d1 dr hp
  have hz3 : J₃.z < 0 := by dsimp [J₃, J₂, J₁, Jet.next]; linarith
  have hc1 : 0 < J₁.c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hC) hZ
  have hz1 : J₁.z < 0 := by dsimp [J₁, Jet.next]; linarith
  have hc2 : 0 < J₂.c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc1) hz1
  have hz2 : J₂.z < 0 := by change J₁.z-1 < 0; linarith
  have hc3 : 0 < J₃.c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc2) hz2
  apply noThree_curvature (m := (m : ℝ)) (n := -J₃.z) (A := J₃.c) (B := -J₃.e) (C := -J₃.h)
    (by positivity) (neg_pos.mpr hz3) hc3
  intro x hx hx0
  have he : J₃.val m x = 0 := (h3 hx.2).symm.trans hx0
  have hm : 0 < x ^ m := pow_pos hx.1 _
  apply (mul_right_cancel₀ hm.ne')
  have hval : J₃.c * (6-x)^J₃.z + J₃.e*x^m + J₃.h*x^(m+1) = 0 := by
    simpa [Jet.val, J₃, J₂, J₁, Jet.next] using he
  rw [mul_assoc, curvature_identity m J₃.z x hx.1 hx.2, pow_succ] at *
  linarith only [hval]

private theorem Jet.positive_near_six (J : Jet) (k : ℕ) (hC : 0 < J.c) (hZ : J.z < 0) :
    ∃ y ∈ Ioo (7/2) 6, 0 < J.val k y := by
  let q := fun y : ℝ => J.a + J.b*y + J.d*y^2 + J.e*y^k + J.h*y^(k+1)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hs : Tendsto (fun x : ℝ => 6-x) (𝓝[<] 6) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (((continuous_sub_left (6 : ℝ)).continuousAt (x := (6 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (6 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with x hx using (show 6-x ∈ Ioi (0 : ℝ) from sub_pos.mpr (show x < 6 from hx))
  have htail : Tendsto (fun x : ℝ => J.c*(6-x)^J.z) (𝓝[<] 6) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero hZ).comp hs).const_mul_atTop hC
  have hnear : ∀ᶠ x in 𝓝[<] (6 : ℝ), q 6 - 1 < q x :=
    nhdsWithin_le_nhds (hq.continuousAt.eventually (Ioi_mem_nhds (show q 6 - 1 < q 6 by linarith)))
  have hin : ∀ᶠ x in 𝓝[<] (6 : ℝ), x ∈ Ioo (7/2) 6 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨x, hx, h₁, h₂⟩ := (hin.and
    ((htail.eventually_gt_atTop (1-q 6)).and hnear)).exists
  exact ⟨x, hx, by dsimp [q] at h₁ h₂; unfold Jet.val; linarith⟩

def tailLinear (p : ℝ) (k : ℕ) (D E : ℝ) : ℝ :=
  2*(1-(5/6:ℝ)^p) - p/5 + (k-2 : ℝ)*D + (k-1 : ℝ)*E

def tailQuadratic (p : ℝ) (k : ℕ) (D E : ℝ) : ℝ :=
  p/5-1+(5/6:ℝ)^p - (k-1 : ℝ)*D - k*E

/-- The polynomial evaluated at each of the 45 scaled inner products. -/
def minorant (p : ℝ) (k : ℕ) (D E x : ℝ) : ℝ :=
  (5/6:ℝ)^p + tailLinear p k D E*x + tailQuadratic p k D E*x^2 + D*x^k + E*x^(k+1)

def potential (p x : ℝ) : ℝ := (5 / (6-x))^p

private def errorJet (p : ℝ) (k : ℕ) (D E : ℝ) : Jet :=
  ⟨5^p, -p, -((5/6:ℝ)^p), -(tailLinear p k D E), -(tailQuadratic p k D E), -D, -E⟩

private theorem kernel_value (p x : ℝ) (hx : x < 6) :
    (5 : ℝ)^p * (6-x)^(-p) = potential p x := by
  rw [potential, div_rpow (by norm_num) (by linarith), rpow_neg (by linarith), div_eq_mul_inv]

private theorem kernel_slope (p x : ℝ) (hx : x < 6) :
    (-((5 : ℝ)^p)*(-p))*(6-x)^(-p-1) = p/(6-x)*potential p x := by
  rw [rpow_sub_one (by linarith : (6-x) ≠ 0), ← kernel_value p x hx]
  ring

private theorem error_value {p D E x : ℝ} {k : ℕ} (hx : x < 6) :
    (errorJet p k D E).val k x = potential p x - minorant p k D E x := by
  unfold Jet.val errorJet minorant
  dsimp only
  rw [kernel_value p x hx]
  ring

private theorem error_deriv {p D E x : ℝ} {k : ℕ} (hx : x < 6) :
    deriv ((errorJet p (k+1) D E).val (k+1)) x =
      p/(6-x)*potential p x - tailLinear p (k+1) D E - 2*tailQuadratic p (k+1) D E*x -
      D*(k+1 : ℝ)*x^k - E*(k+2 : ℝ)*x^(k+1) := by
  rw [(Jet.hasDeriv _ k hx).deriv]
  unfold Jet.val Jet.next errorJet
  dsimp only
  rw [kernel_slope p x hx]
  ring

private theorem at_zero (p D E : ℝ) {k : ℕ} (hk : 0 < k) :
    (errorJet p k D E).val k 0 = 0 := by
  rw [error_value (by norm_num)]
  simp [potential, minorant, zero_pow (Nat.ne_of_gt hk)]

private theorem at_one (p D E : ℝ) (k : ℕ) : (errorJet p k D E).val k 1 = 0 := by
  rw [error_value (by norm_num)]
  norm_num [potential, minorant, tailLinear, tailQuadratic]
  ring

private theorem slope_one (p D E : ℝ) (k : ℕ) :
    deriv ((errorJet p (k+1) D E).val (k+1)) 1 = 0 := by
  rw [error_deriv (by norm_num)]
  norm_num [potential, tailLinear, tailQuadratic]
  ring

private theorem at_contact {p D E : ℝ} {k : ℕ}
    (hmass : D*basisValue k + E*basisValue (k+1) = V p) :
    (errorJet p k D E).val k (7/2) = 0 := by
  rw [error_value (by norm_num)]
  unfold basisValue V at hmass
  unfold potential minorant tailLinear tailQuadratic
  norm_num at hmass ⊢
  linear_combination -hmass

private theorem value_slope {k : ℕ} (hk : 7 ≤ k) :
    basisValue k * basisSlope k = ((k : ℝ) * (7/2 : ℝ)^k -
      2*(k-1 : ℝ)*(7/2)^2 + (k-2 : ℝ)*(7/2)) / (7/2) := by
  have hp : 0 < basisValue k := lt_trans (by positivity) (basisValue_lower hk)
  unfold basisSlope
  change basisValue k * (_ / ((7/2) * basisValue k)) = _
  field_simp [hp.ne']

private theorem slope_contact {p D E : ℝ} {k : ℕ} (hk : 7 ≤ k+1)
    (hslope : D*basisValue (k+1)*basisSlope (k+1) + E*basisValue (k+1+1)*basisSlope (k+1+1) = W p) :
    deriv ((errorJet p (k+1) D E).val (k+1)) (7/2) = 0 := by
  rw [error_deriv (by norm_num)]
  rw [mul_assoc, value_slope hk, mul_assoc E, value_slope (by omega)] at hslope
  unfold W at hslope
  norm_num [potential, tailLinear, tailQuadratic] at hslope ⊢
  linear_combination -hslope

/-- The two-power minorant of Appendix C.2, with strict inequality away
from exactly the three contact points. All coefficient bounds and all
contact assertions hold on the full real exponent half-line. -/
theorem tail_minorant {p : ℝ} (hp : 15 / 4 ≤ p) :
    ∃ (k : ℕ) (D E : ℝ), 7 ≤ k ∧ 0 ≤ D ∧ 0 ≤ E ∧
      0 < tailQuadratic p k D E ∧ 0 < tailLinear p k D E + 6*tailQuadratic p k D E ∧
      ∀ x ∈ Ico 0 6, minorant p k D E x ≤ potential p x ∧
        (minorant p k D E x = potential p x ↔ x = 0 ∨ x = 1 ∨ x = 7/2) := by
  obtain ⟨k, D, E, hk, hD, hE, hm, hs, hQ, hL⟩ := tail_coefficients hp
  obtain ⟨m, hm' : k = m+3⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  subst k
  let J := errorJet p (m+3) D E
  have hc : 0 < J.c := rpow_pos_of_pos (by norm_num) p
  have hz : J.z < 0 := neg_lt_zero.mpr (by linarith)
  have sgn := jet_sign J m hc hz (at_zero p D E (by omega)) (at_one p D E _) (at_contact hm)
    (slope_one p D E (m+2)) (slope_contact hk hs) (J.positive_near_six _ hc hz)
  refine ⟨m+3, D, E, hk, hD, hE, hQ, ?_, ?_⟩
  · unfold tailLinear tailQuadratic
    linarith only [hL]
  · intro x hx
    have h := sgn x hx
    change 0 ≤ (errorJet p (m+3) D E).val (m+3) x ∧ _ at h
    rw [error_value hx.2] at h
    exact ⟨sub_nonneg.mp h.1, eq_comm.trans (sub_eq_zero.symm.trans h.2)⟩

end Riesz10S3.Tail
