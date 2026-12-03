import RieszProof.Geometry
import RieszProof.MomentsCloud
import RieszProof.TriangleResidual
import CAP.Schema.ThreePoint.Triples
import CAP.Wsos.Sphere3
import S3N10.Typed
import Mathlib.Analysis.Matrix.Order

/-! Summing (P1) over physical triangles and lifting the four seed inequalities. -/
noncomputable section
namespace Riesz10S3.Moments
open Finset Matrix CAP.ThreePoint CAP.Wsos Triangle

private abbrev Label := Fin 10
private def t (X : Cloud) (i j : Label) := inner ℝ (X i) (X j)

private theorem den_pos (r : Fin 4) : 0 < denominator r := by
  fin_cases r <;> decide

private theorem integer_psd (r : Fin 4) (k : Fin 5) :
    ((integerBlock r k).map (Int.cast : ℤ → ℝ)).PosSemidef := by
  have hc := (block_posDef r k).posSemidef.smul (show 0 ≤ (denominator r : ℝ) by positivity)
  simpa [block, smul_smul, (show (denominator r : ℝ) ≠ 0 by exact_mod_cast (den_pos r).ne')] using hc

private theorem kernel_eq (k : Fin 5) (u v w : ℝ) :
    (k.val.factorial : ℝ) * kernel k u v w =
      qV (w-u*v) ((1-u^2)*(1-v^2)) k := by
  fin_cases k <;> norm_num [kernel,qV,qPair,Nat.factorial] <;> ring

private theorem feasible_triangle {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (i j l : Label) :
    Feasible (t X i j) (t X i l) (t X j l) := by
  have hab (a b : Label) : t X a b ∈ Set.Icc (-1:ℝ) 1 := by
    simpa [t, abs_le, hX] using abs_real_inner_le_norm (X a) (X b)
  exact ⟨hab i j, hab i l, hab j l, S3N10.gram3_nonneg (hX i) (hX j) (hX l)⟩

private theorem t_sym (X : Cloud) (i j : Label) : t X i j = t X j i := real_inner_comm _ _
private theorem t_self {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (i : Label) : t X i i = 1 := by
  simp [t,hX]

private def kernelMatrix (X : Cloud) (root : Label) (k : Fin 5) : Matrix Label Label ℝ :=
  fun i j => kernel k (t X root i) (t X root j) (t X i j)

private theorem kernel_sym (k : Fin 5) (u v w : ℝ) : kernel k u v w = kernel k v u w := by
  fin_cases k <;> norm_num [kernel] <;> ring

private theorem kernel_psd {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (root : Label) (k : Fin 5) :
    (kernelMatrix X root k).PosSemidef := by
  obtain ⟨a,b,c,h⟩ := frame_coords4 (X root) (hX root)
  have hA (i j : Label) : t X i j - t X root i * t X root j =
      a (X i)*a (X j)+b (X i)*b (X j)+c (X i)*c (X j) := by
    unfold t
    linear_combination h (X i) (X j)
  have hW (i : Label) : 1 - (t X root i)^2 = a (X i)^2+b (X i)^2+c (X i)^2 := by
    simpa only [t_self hX, ← sq] using hA i i
  have hs (i j : Label) :
      qV (a (X i)*a (X j)+b (X i)*b (X j)+c (X i)*c (X j))
        ((a (X i)^2+b (X i)^2+c (X i)^2)*(a (X j)^2+b (X j)^2+c (X j)^2)) k =
      (k.val.factorial : ℝ)*kernelMatrix X root k i j := by
    rw [← hA, ← hW, ← hW, ← kernel_eq]
    rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [star_trivial, kernelMatrix, t_sym X j i] using kernel_sym k (t X root j) (t X root i) (t X i j)
  · intro α
    have hq := qV_quad_nonneg k (by omega) α (fun i => a (X i)) (fun i => b (X i)) (fun i => c (X i))
    have hscaled : 0 ≤ (k.val.factorial : ℝ) * (star α ⬝ᵥ (kernelMatrix X root k *ᵥ α)) := by
      convert hq using 1
      simp only [hs,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    exact nonneg_of_mul_nonneg_right hscaled (by positivity : 0 < (k.val.factorial : ℝ))

private def features (X : Cloud) (root : Label) (k : Fin 5) : Matrix (Fin (order k)) Label ℝ :=
  fun i j => basisEntry k i (t X root j)

private def basisMatrix (r : Fin 4) (X : Cloud) (root : Label) (k : Fin 5) : Matrix Label Label ℝ :=
  fun i j => bilinearNumerator r k (t X root i) (t X root j)

private theorem bilinear_psd (r : Fin 4) (X : Cloud) (root : Label) (k : Fin 5) :
    (basisMatrix r X root k).PosSemidef := by
  have hb := (integer_psd r k).conjTranspose_mul_mul_same (features X root k)
  have he : basisMatrix r X root k =
      (features X root k)ᴴ * ((integerBlock r k).map (Int.cast : ℤ → ℝ)) * features X root k := by
    ext i j
    simp only [basisMatrix, bilinearNumerator, Matrix.mul_apply, features, Matrix.conjTranspose_apply,
      star_trivial, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact he ▸ hb

private theorem kernel_diag (k : Fin 5) (u : ℝ) : kernel k u u 1 = (1-u^2)^k.val := by
  fin_cases k <;> norm_num [kernel] <;> ring

private def tripleSum (X : Cloud) :
    (ℝ → ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := sum3 (onT (t X) F)
  map_add' F G := by
    rw [← sum3_add]
    exact sum3_congr fun i j k => by by_cases he : Distinct3 i j k <;> simp [onT,he]
  map_smul' c F := by
    change sum3 (onT (t X) (c • F)) = c * sum3 (onT (t X) F)
    rw [← sum3_smul]
    exact sum3_congr fun i j k => by by_cases he : Distinct3 i j k <;> simp [onT,he]

private def single (f : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun u _ _ => f u

private def pairSum (X : Cloud) (f : ℝ → ℝ) : ℝ := ∑ e ∈ edges, f (t X e.1 e.2)

private theorem triple_single (X : Cloud) (f : ℝ → ℝ) :
    tripleSum X (single f) = 16 * pairSum X f := by
  have he := sum3_pairs fun i j : Label => f (t X i j)
  rw [sum_ne_eq_two_mul_sum_lt _ (fun i j => congrArg f (t_sym X i j))] at he
  change sum3 (fun i j k => if Distinct3 i j k then f (t X i j) else 0) = _
  rw [he]
  norm_num [pairSum, edges, Finset.sum_sigma, Finset.filter_lt_eq_Ioi, Label]
  ring

private def interaction (r : Fin 4) (u v w : ℝ) : ℝ :=
  ∑ k : Fin 5, kernel k u v w * bilinearNumerator r k u v

private theorem rooted_split (r : Fin 4) (u v w : ℝ) :
    rootedNumerator r u v w = interaction r u u 1 + 8 * interaction r u v w := by
  simp [interaction,rootedNumerator,kernel_diag,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

private theorem all_interactions {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (root : Label) (r : Fin 4) :
    0 ≤ ∑ i, ∑ j, if root ≠ i ∧ root ≠ j then
      interaction r (t X root i) (t X root j) (t X i j) else 0 := by
  let α (i : Label) : ℝ := if root ≠ i then 1 else 0
  have hk (k : Fin 5) :=
    ((kernel_psd hX root k).hadamard (bilinear_psd r X root k)).dotProduct_mulVec_nonneg α
  have hsum := sum_nonneg (s := univ) (fun k _ => hk k)
  simp only [dotProduct, Matrix.mulVec,Matrix.hadamard_apply,Pi.star_apply,star_trivial,
    Finset.mul_sum] at hsum
  rw [sum_comm] at hsum
  have hr (i : Label) : (∑ k, ∑ j, α i * (kernelMatrix X root k i j * basisMatrix r X root k i j * α j)) =
      ∑ j, ∑ k, α i * (kernelMatrix X root k i j * basisMatrix r X root k i j * α j) := sum_comm
  simp_rw [hr] at hsum
  convert! hsum using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : root = i <;> by_cases hj : root = j <;>
    simp [α,hi,hj,interaction,kernelMatrix,basisMatrix]

private theorem triple_rooted_nonneg {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (r : Fin 4) :
    0 ≤ tripleSum X (rootedNumerator r) := by
  let F (i j k : Label) := if i ≠ j ∧ i ≠ k then interaction r (t X i j) (t X i k) (t X j k) else 0
  have hs := sum3_split F
  have hpos : 0 ≤ sum3 F := sum_nonneg fun i _ => all_interactions hX i r
  have hp : (fun i j k => if Distinct3 i j k then F i j k else 0) = onT (t X) (interaction r) :=
    funext fun i => funext fun j => funext fun k => by
      by_cases hd : Distinct3 i j k
      · simp [onT,hd,F,hd.1,hd.2.1]
      · simp [onT,hd]
  rw [hp] at hs
  simp (config := {contextual := true}) [F,t_self hX] at hs
  have hdiag := sum3_pairs (fun i j : Label => interaction r (t X i j) (t X i j) 1)
  norm_num only [Label,Fintype.card_fin,Nat.cast_ofNat,ite_not] at hdiag
  have split : rootedNumerator r = single (fun u => interaction r u u 1) + (8:ℝ) • interaction r :=
    funext fun u => funext fun v => funext fun w => rooted_split r u v w
  rw [split,map_add,map_smul,smul_eq_mul]
  change 0 ≤ (sum3 fun i j k => if Distinct3 i j k then interaction r (t X i j) (t X i j) 1 else 0) +
    8 * sum3 (onT (t X) (interaction r))
  dsimp only [F] at hpos
  linarith only [hs,hdiag,hpos]

private def adjusted (r : Fin 4) (u : ℝ) : ℝ :=
  potential r u - (potential r (-2/3:ℝ) + 2*potential r (1/6:ℝ))/3 -
    weight r 0 * (u+1/9) - weight r 1 * (u^2 - 1/6)

set_option maxHeartbeats 3000000 in
private theorem oneRootCompares (X : Cloud) (r : Fin 4) :
    tripleSum X (residual r) = tripleSum X (single (adjusted r)) -
      (denominator r : ℝ)⁻¹ * tripleSum X (rootedNumerator r) := by
  let Z (u v w : ℝ) := residual r u v w - adjusted r u + (denominator r : ℝ)⁻¹ * rootedNumerator r u v w
  have hv : (tripleSum X) Z = 0 := by
    refine sum3_six (t X) (t_sym X) Z (fun u v w => ?_)
    norm_num [Z, Triangle.residual, adjusted, weight, div_eq_mul_inv]
    ring
  change (tripleSum X) ((residual r - single (adjusted r)) +
    (denominator r : ℝ)⁻¹ • rootedNumerator r) = 0 at hv
  rw [map_add, map_sub, map_smul, smul_eq_mul] at hv
  linarith only [hv]

private theorem pair_inner (X : Cloud) (hX : ∀ i, ‖X i‖ = 1) :
    pairSum X id = (centroidSq X - 10)/2 := by
  simpa [pairSum,edges,Finset.sum_sigma,t] using sum_pair_inner_of_unit hX

private theorem pair_inner_sq (X : Cloud) (hX : ∀ i, ‖X i‖ = 1) :
    pairSum X (fun u => u^2) = (frameDefect X + 15)/2 := by
  simpa [pairSum,edges,Finset.sum_sigma,t] using sum_pair_inner_sq_of_unit hX

private theorem adjusted_sum (X : Cloud) (hX : ∀ i, ‖X i‖ = 1) (r : Fin 4) :
    pairSum X (adjusted r) = pairSum X (potential r) -
    (15*potential r (-2/3:ℝ) + 30*potential r (1/6:ℝ)) -
    weight r 0 * (centroidSq X / 2) - weight r 1 * (frameDefect X / 2) := by
  have h1 := pair_inner X hX
  have h2 := pair_inner_sq X hX
  simp only [pairSum,adjusted,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_const, edges_card, nsmul_eq_mul, Nat.cast_ofNat,id_eq] at h1 h2 ⊢
  rw [h1,h2]
  ring

/-- The four residual inequalities (P1) give the seed comparisons for every
unit cloud, with the two positive weights and the matrix blocks checked in C2. -/
theorem seedBound {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (r : Fin 4)
    (hres : ∀ u v w : ℝ, Feasible u v w → 0 ≤ residual r u v w) :
    15*potential r (-2/3:ℝ) + 30*potential r (1/6:ℝ) ≤
      ∑ e ∈ edges, potential r (inner ℝ (X e.1) (X e.2)) := by
  have ht : 0 ≤ tripleSum X (residual r) := by
    refine sum3_nonneg (F := onT (t X) (residual r)) (fun i j l => ?_)
    by_cases hij : Distinct3 i j l <;> simp [onT,hij, hres _ _ _ (feasible_triangle hX i j l)]
  rw [oneRootCompares, triple_single, adjusted_sum X hX] at ht
  change 15*potential r _+30*potential r _ ≤ pairSum X (potential r)
  nlinarith only [ht, mul_nonneg (first_weights_pos r).1.le (show 0 ≤ centroidSq X from sq_nonneg _),
    mul_nonneg (first_weights_pos r).2.le (frameDefect_nonneg X),
    mul_nonneg (show 0 ≤ (denominator r : ℝ)⁻¹ by positivity) (triple_rooted_nonneg hX r)]

private def z (X : Cloud) (i : EdgeIndex) : ℝ := (6/7)*(1+t X i.1 i.2)

private theorem z_nonneg {X : Cloud} (hX : ∀ i, ‖X i‖ = 1) (e : EdgeIndex) : 0 ≤ z X e := by
  have h := abs_real_inner_le_norm (X e.1) (X e.2)
  simp only [hX,mul_one,abs_le] at h
  unfold z t
  linarith only [h.1]

private theorem seed_eq_basis (r : Fin 4) (u : ℝ) :
    potential r u = Petersen.PowerLift.basis (2/7) r ((6/7)*(1+u)) := by
  fin_cases r <;> norm_num [potential, Petersen.PowerLift.basis, Petersen.PowerLift.node] <;> ring

/-- A2 for every ten unit vectors. The only external premise is the precise C3
residual bound on feasible triangles; the positive matrix blocks are built in. -/
theorem powerGap_nonneg_of_triangle_residuals {X : Cloud} (hX : ∀ i, ‖X i‖ = 1)
    (hres : ∀ (r : Fin 4) (u v w : ℝ), Feasible u v w → 0 ≤ residual r u v w) (n : ℕ) (hn : 7 ≤ n) :
    0 ≤ powerGap n X := by
  have src (r : Fin 4) := seedBound hX r (hres r)
  have momentSeed (j : ℕ) (hj : j < 4) :
      0 ≤ Petersen.PowerLift.momentGap edges (z X) (2/7) j 0 := by
    have h := src ⟨j,hj⟩
    simp only [seed_eq_basis, show (6/7:ℝ)*(1+(-2/3))=2/7 by norm_num,
      show (6/7:ℝ)*(1+1/6)=1 by norm_num] at h
    change 0 ≤ (∑ e ∈ edges, (z X e)^0 * Petersen.PowerLift.basis (2/7) j (z X e)) -
      15 * ((2/7:ℝ)^0 * Petersen.PowerLift.basis (2/7) j (2/7)) -
      30 * ((1:ℝ)^0 * Petersen.PowerLift.basis (2/7) j 1)
    simp only [pow_zero, one_mul,z,t]
    linarith only [h]
  have hk := powerComparison edges (z X) (fun e _ => z_nonneg hX e) momentSeed n hn
  have hscale (e : EdgeIndex) : (7/2)*z X e = shiftedDot X e := by
    unfold z shiftedDot t
    ring
  simp_rw [hscale] at hk
  unfold powerGap
  linarith only [hk]

#print axioms powerGap_nonneg_of_triangle_residuals

end Riesz10S3.Moments
