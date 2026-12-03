import Subharmonic.QCoreBounds
import Subharmonic.QCoreReference

/-! The strict fixed gate in the pentagon core. -/
noncomputable section
namespace Subharmonic.QCore
open S3N10 hiding E4
open Finset

private theorem gram_rigid {X : Cloud} (hx : UnitCloud X)
    (hg : ∀ i j, i < j → z X i j = refZ i j) : Subharmonic.Congruent X Q := by
  let coords (i : Fin 10) := (X i).ofLp
  have hS : OnSphere coords := (onSphere_iff coords).2 hx
  obtain ⟨U, hU, σ, h⟩ := congruent_Qstar_of_inner hS (Equiv.refl _) (fun i j hij => by
    change inner ℝ (X i) (X j) = gQc i j
    have := hg i j hij
    unfold z refZ at this
    linarith)
  have horth : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  let T : Riesz10S3.Point →ₗᵢ[ℝ] Riesz10S3.Point := ⟨Matrix.toEuclideanLin U, fun v => by
    have he : dotProduct (U.mulVec v.ofLp) (U.mulVec v.ofLp) = dotProduct v.ofLp v.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa [sq, dotProduct] using he⟩
  refine ⟨T.toLinearIsometryEquiv rfl, σ, fun i => ?_⟩
  rw [Q_eq_pt]
  exact congrArg (WithLp.toLp 2) (h i)

private theorem zsum_g (X : Cloud) (m : Model) :
    zSum X (g m) = (55/8-m.eta)*zSum X w - zSum X (fun v => (w v)^2) - zSum X (h m) := by
  simp only [zSum, Subharmonic.pairSum, g, sum_sub_distrib, mul_sum]

private theorem moment_pay {X : Cloud} (m : Model) (hm : m = outer ∨ m = innerModel)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → 0 ≤ delta X (fun v => v^k)) :
    0 ≤ delta X (h m) := by
  have eq : delta X (h m) = m.h₁*delta X (fun v => v^1) + m.h₂*delta X (fun v => v^2) +
      m.h₃*delta X (fun v => v^3) + m.h₆*delta X (fun v => v^6) := by
    simp only [delta, zSum, Subharmonic.pairSum, h, sum_add_distrib, ← mul_sum, pow_one]
    ring
  rw [eq]
  rcases hm with rfl | rfl <;>
    norm_num only [outer, innerModel] <;>
    linarith only [hmom 1 (by decide) (by decide), hmom 2 (by decide) (by decide),
      hmom 3 (by decide) (by decide), hmom 6 (by decide) (by decide)]

/-- Section 6. A capped, labeled two-cycle cloud either is in the reference
orbit or satisfies the strict harmonic/fourth-energy inequality. -/
theorem gate {X : Cloud} (hx : UnitCloud X) (hin : InCell 100 ivQ X)
    (hd : DeepIs codeC5C5 X) (hf : ∀ i j, i ≠ j → -43/50 < inner ℝ (X i) (X j))
    (hc : Capped X) (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → 0 ≤ delta X (fun v => v^k)) :
    Subharmonic.Congruent X Q ∨ 0 < 55/8 * H X - (Subharmonic.E4 X - 49/4) := by
  by_cases all : ∀ i j, i < j → z X i j = refZ i j
  · exact Or.inl (gram_rigid hx all)
  right
  push Not at all
  obtain ⟨i, j, hij, hn⟩ := all
  obtain ⟨m, L, hm, hb, hp⟩ := choose_model hx hin hd hf hc
  have hgt := ((hp i j hij).2 hn).trans_le (CellP.pairSum_single_le (fun l k h => (hp l k h).1) hij)
  rw [CellP.pairSum_add, CellP.pairSum_sub, sum_refZ, CellP.pairSum_mul_left] at hgt
  have hXS : CellP.pairSum (fun i j => g m (z X i j)) = zSum X (g m) := by
    simp only [CellP.pairSum, filter_lt_eq_Ioi, zSum, Subharmonic.pairSum]
  rw [hXS, zsum_g, zsum_g, zSum_w hx, reference_w.1, reference_w.2] at hgt
  have hη : 0 ≤ m.eta := by rcases hm with rfl | rfl <;> norm_num [outer, innerModel]
  have hpayment := mul_le_mul_of_nonneg_left hb hη
  have hmoment := moment_pay m hm hmom
  unfold delta at hmoment
  change 0 < 55/8*(energyE X-45/2) - (zSum X (fun v => (w v)^2) - 49/4)
  unfold H at hpayment
  nlinarith only [hgt, hpayment, hmoment]

#print axioms gate

end Subharmonic.QCore
