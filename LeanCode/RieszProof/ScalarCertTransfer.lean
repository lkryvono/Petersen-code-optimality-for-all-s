import RieszProof.ScalarCertMiddle

namespace Riesz10S3.ScalarMiddle

private theorem diff_scaled {a b c d : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ d) :
    |a*c| ≤ b*d := by
  rw [abs_mul]
  exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg a).trans ha)

/-- Uniform errors of all mixed-potential coefficients in the Taylor enclosure. -/
theorem coefficient_errors {y E T : ℝ} (hl : 0 ≤ y) (hu : y ≤ 1.7) (hE : |E-T| ≤ eps) :
    |D y E-D y T| ≤ 2*eps ∧ |U y E-U y T| ≤ 2*eps ∧
    |lam y E-lam y T| ≤ 2*eps/12905.859375 ∧
    |10/3*(D y E-38642.578125*lam y E) - 10/3*(D y T-38642.578125*lam y T)| ≤ 27*eps ∧
    |d y E-d y T| ≤ 3*eps ∧ |hp y E-hp y T| ≤ 63*eps := by
  have hD : |D y E-D y T| ≤ 2*eps := by
    rw [show D y E-D y T = (2*y-2)*(E-T) by unfold D; ring]
    exact diff_scaled (abs_le.mpr (by constructor <;> linarith)) hE
  have hU : |U y E-U y T| ≤ 2*eps := by
    rw [show U y E-U y T = (y-2)*(E-T) by unfold U; ring]
    exact diff_scaled (abs_le.mpr (by constructor <;> linarith)) hE
  have hlam : |lam y E-lam y T| ≤ 2*eps/12905.859375 := by
    simpa only [lam, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12905.859375)] using
      div_le_div_of_nonneg_right hU (by norm_num : (0 : ℝ) ≤ 12905.859375)
  obtain ⟨Da,Db⟩ := abs_le.mp hD
  obtain ⟨La,Lb⟩ := abs_le.mp hlam
  have heps : 0 < eps := by norm_num [eps]
  have H : |10/3*(D y E-38642.578125*lam y E) -
      10/3*(D y T-38642.578125*lam y T)| ≤ 27*eps := by
    apply abs_le.mpr
    norm_num at La Lb ⊢
    constructor <;> linarith
  have hcost : |d y E-d y T| ≤ 3*eps := by
    apply abs_le.mpr
    norm_num [d] at La Lb ⊢
    constructor <;> linarith
  refine ⟨hD, hU, hlam, H, hcost, abs_le.mpr ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp H
  obtain ⟨c,e⟩ := abs_le.mp hcost
  unfold hp
  constructor <;> linarith

noncomputable def Bpoly (x : ℝ) := 383.4375 + 52.5*x + x^2/4 - 3*x^3 - x^4

theorem Bpoly_bound {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4.71) : |Bpoly x| < 1500 := by
  apply abs_lt.mpr
  unfold Bpoly
  have h₂ := pow_le_pow_left₀ hl hu 2
  have h₃ := pow_le_pow_left₀ hl hu 3
  have h₄ := pow_le_pow_left₀ hl hu 4
  norm_num at h₂ h₃ h₄
  constructor <;> nlinarith [pow_nonneg hl 3, pow_nonneg hl 4, sq_nonneg x]

/-- Real transfer of the lower-polynomial and normalization bounds. The input `hK`
is precisely the lower bound for the divided-difference series. -/
theorem enclosure_transfer {y x K Klo : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1.7) (hx : 0 ≤ x)
    (hxu : x ≤ 4.71) (hK : Klo ≤ K) :
    let E := (2 : ℝ)^(1+y)
    let T := polyExp y
    let R := (41-6*x)*(K-lam y E*Bpoly x) - d y E/6
    let Rlo := (41-6*x)*(Klo-lam y T*Bpoly x-0.25*eps) - d y T/6-eps/2
    Rlo ≤ R ∧ hp y T - 63*eps ≤ hp y E ∧ hp y E ≤ hp y T + 63*eps := by
  let E := (2 : ℝ)^(1+y)
  let T := polyExp y
  have err : |E-T| < eps := by
    convert ScalarCert.two_taylor_error hy hu using 1 <;> norm_num [E,T,eps,polyExp]
  obtain ⟨_, _, hlam, _, hd, hh⟩ := coefficient_errors hy hu err.le
  have hprod := diff_scaled hlam (Bpoly_bound hx hxu).le
  have hp := (abs_le.mp hprod).2
  have heps : 0 < eps := by norm_num [eps]
  have hlocal : Klo-lam y T*Bpoly x-0.25*eps ≤ K-lam y E*Bpoly x := by
    norm_num at hp ⊢
    nlinarith only [hp, hK, heps]
  have hweighted := mul_le_mul_of_nonneg_left hlocal (show 0 ≤ 41-6*x by linarith)
  change (41-6*x)*(Klo-lam y T*Bpoly x-0.25*eps) - d y T/6-eps/2 ≤
      (41-6*x)*(K-lam y E*Bpoly x) - d y E/6 ∧ _
  exact ⟨by linarith only [hweighted, (abs_le.mp hd).2],
    by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩

end Riesz10S3.ScalarMiddle
