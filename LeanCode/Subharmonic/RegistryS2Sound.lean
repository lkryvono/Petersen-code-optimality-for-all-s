import Subharmonic.RegistryS2Data
import S3N10.Tree

/-! Bernstein evaluation on the capped part of the original MMO cube.
Only the affine parameters of the Bernstein box change. All Chebyshev
coordinates, shares, matrix blocks and polynomial coefficients keep their
original meaning. -/
namespace Subharmonic.RegistryS2
open S3N10 CAP CAP.Bernstein N14.Box

private noncomputable def scaledPoint (x y z : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then x else if i = 1 then 21*y/20 else 21*z/20

private theorem prefix_root (n V a A coeffs : ℕ)
    (h : rootOk (prefixBox (bP n V a A)) coeffs = true) (x y z : ℝ) :
    ∃ f, Arr (bP n V a A) A (rootX (prefixBox (bP n V a A)) coeffs) f ∧
      Phi (n+1) (hwω n (fun i => 1-scaledPoint x y z i) (scaledPoint x y z)) f =
        A + (21:ℝ)^n * 21^n * pEval (bP n V a A) coeffs x y z := by
  obtain ⟨f, hf, he⟩ := rootX_val _ _ h
  refine ⟨f,hf,?_⟩
  have e₂ : (21:ℝ)*y = 0+20*(21*y/20)-0 := by ring
  have e₃ : (21:ℝ)*z = 0+20*(21*z/20)-0 := by ring
  unfold scaledPoint
  simpa only [prefixBox, bP, Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul, pEval, coef] using
    he x y z x (21*y/20) (21*z/20)
      (by simp [prefixBox,bP]) (by simpa [prefixBox,bP] using e₂)
      (by simpa [prefixBox,bP] using e₃)

/-- An exact subdivision of the prefix Bernstein arrays implies the
original residual inequality on the indicated restricted local coordinates. -/
theorem prefix_positive (C : Cert) (p : Pat) (Q : PatP)
    (hs : sizesOk C Q p = true)
    (hH : rootOk (prefixBox Q.pH) (narrow Q Q.aW Q.r (kronH C Q p)) = true)
    (hG : rootOk (prefixBox Q.pG) (narrow Q Q.aWG Q.rG (kronG C Q p)) = true)
    (hb : GoodT Q.pH Q.AG
      (rootX (prefixBox Q.pH) (narrow Q Q.aW Q.r (kronH C Q p)))
      [rootX (prefixBox Q.pG) (narrow Q Q.aWG Q.rG (kronG C Q p))])
    (x y z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 20/21)
    (hz : 0 ≤ z) (hz' : z ≤ 20/21)
    (hg : gramA (algR ℝ) C p x y z ≤ 0) : 0 ≤ slackA (algR ℝ) C p x y z := by
  obtain ⟨f, hf, ef⟩ := prefix_root _ _ _ _ _ hH x y z
  obtain ⟨g, hga, eg⟩ := prefix_root _ _ _ _ _ hG x y z
  let v := scaledPoint x y z
  let u := fun i => 1-v i
  have hv (i : ℕ) : 0 ≤ v i := by unfold v scaledPoint; split_ifs <;> linarith
  have hu (i : ℕ) : 0 ≤ u i := by unfold u v scaledPoint; split_ifs <;> linarith
  have hJ : Jv Q.n u v = 1 := by simp [Jv, u]
  have hpG := (read_gram C Q p hs Q.AG x y z hx hy hz).trans hg
  have hpolG := nonpos_of_mul_nonpos_right hpG (show (0:ℝ) < 2^Q.rG by positivity)
  have hweight : 0 < (21:ℝ)^Q.n*21^Q.n := by positivity
  have htotal := mul_nonpos_of_nonneg_of_nonpos hweight.le hpolG
  have guard : ∀ g' ∈ [g], Phi (Q.n+1) (hwω Q.n u v) g' ≤ Q.AG * Jv Q.n u v := by
    intro g' hmem
    obtain rfl := List.mem_singleton.mp hmem
    rw [hJ, mul_one]
    exact eg.trans_le (by linarith only [htotal])
  have pos := hb f [g] hf (.cons hga .nil) u v hu hv guard
  change (Q.A:ℝ) * Jv Q.n u v ≤ Phi (Q.n+1) (hwω Q.n u v) f at pos
  rw [hJ, mul_one] at pos
  have weighted := pos.trans_eq ef
  have hn := nonneg_of_mul_nonneg_right (le_of_add_le_add_left
    (show (Q.A:ℝ) + 0 ≤ Q.A + _ by simpa only [add_zero] using weighted)) hweight
  exact (mul_nonneg (show (0:ℝ) ≤ 2^Q.r by positivity) hn).trans
    (read_slack C Q p hs Q.A x y z hx hy hz)

end Subharmonic.RegistryS2
