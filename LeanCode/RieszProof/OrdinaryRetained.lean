import RieszProof.MatchingCertRetained
import RieszProof.MomentsCloud
import Mathlib.Tactic

/-! Retaining individual columns of the degree-zero block of the original
harmonic certificate on a labeled configuration. -/
noncomputable section
namespace Riesz10S3.Ordinary
open Finset S3N10 CAP.ThreePoint HarmonicRetained

abbrev Column := List (List ℤ)

def columns (C : Cert) (r : ℕ) : List Column := nthD [] (nthD [] C.blocks r) 0

def value (C : Cert) (col : Column) (ty : ℕ) (t : ℝ) : ℝ :=
  lincomb (algR ℝ) (nthD [] col ty) (varR C ty t).T / 2^40

def rootColumn (C : Cert) (L : Lab) (X : Cloud) (i : Fin 10) (col : Column) : ℝ :=
  ∑ j, if j = i then 0 else value C col (L.tyc i j) (inner ℝ (X i) (X j))

private def withoutZero (C : Cert) (r : ℕ) : Cert :=
  {C with blocks := [((nthD [] C.blocks r).set 0 [])]}

private theorem sameGo (C : Cert) (r β γ : ℕ) (P Q R : List ℝ) :
    ∀ (blocks : List (List Column)) (k : ℕ),
    rootedGo (algR ℝ) (withoutZero C r) β γ P Q R blocks k = rootedGo (algR ℝ) C β γ P Q R blocks k
  | [], _ => rfl
  | B :: Bs, k => by
    simp only [rootedGo,sameGo C r β γ P Q R Bs (k+1)]
    rfl

private theorem removeZero (C : Cert) (hq : 1 ≤ C.q0) (r β γ : ℕ) (u v w : ℝ) :
    sform C r β γ u v w = sform (withoutZero C r) 0 β γ u v w +
    bil (algR ℝ) β γ (varR C β u).T (varR C γ v).T (columns C r) / 2^80 := by
  let P := varR C β u
  let Q := varR C γ v
  let R := qlist (algR ℝ) C.q0 P.P Q.P (C.q0*w) C.K
  change rootedGo (algR ℝ) C β γ P.T Q.T R (nthD [] C.blocks r) 0 / C.c2 =
    rootedGo (algR ℝ) (withoutZero C r) β γ P.T Q.T R ((nthD [] C.blocks r).set 0 []) 0 / C.c2 +
    bil (algR ℝ) β γ P.T Q.T (nthD [] (nthD [] C.blocks r) 0) / 2^80
  rw [sameGo]
  cases hh : nthD [] C.blocks r with
  | nil => simp [rootedGo,bil,nthD]
  | cons B Bs =>
    simp only [List.set_cons_zero,nthD,rootedGo,algR_add,algR_mul,algR_nat,bil]
    have hQ : nthD ((0:ℕ):ℝ) R 0 = 1 := by simp [R,qlist,nthD]
    rw [hQ,show C.fk 0 = C.kf by simp [Cert.fk,Cert.kf],C.c2_cast]
    field_simp [show (C.kf:ℝ) ≠ 0 by exact_mod_cast (C.kf_pos hq).ne']
    ring

private theorem bilColumns (C : Cert) (L : Lab) (X : Cloud) (i : Fin 10) :
    ∀ cs : List Column,
    (∑ j : Fin 10, ∑ k : Fin 10, if j=i ∨ k=i then 0 else
      bil (algR ℝ) (L.tyc i j) (L.tyc i k) (varR C (L.tyc i j) (inner ℝ (X i) (X j))).T
      (varR C (L.tyc i k) (inner ℝ (X i) (X k))).T cs / 2^80) =
    (cs.map (fun col => (rootColumn C L X i col)^2)).sum
  | [] => by simp [bil]
  | c::cs => by
    have ih := bilColumns C L X i cs
    let T (j : Fin 10) := (varR C (L.tyc i j) (inner ℝ (X i) (X j))).T
    let B (j k : Fin 10) (ws : List Column) : ℝ := if j=i ∨ k=i then 0 else
      bil (algR ℝ) (L.tyc i j) (L.tyc i k) (T j) (T k) ws / 2^80
    let f (j : Fin 10) := if j=i then 0 else value C c (L.tyc i j) (inner ℝ (X i) (X j))
    have step (j k : Fin 10) : B j k (c::cs) = f j*f k + B j k cs := by
      by_cases hj : j=i <;> by_cases hk : k=i <;> simp [B,f,T,hj,hk,value,bil] <;> ring
    change (∑ j, ∑ k, B j k (c::cs)) = _
    simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,List.map_cons,List.sum_cons]
    change (∑ j, f j)*(∑ j, f j) + (∑ j, ∑ k, B j k cs) = (∑ j, f j)^2 + _
    exact congrArg₂ (·+·) (sq _).symm ih

theorem retained_root (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (X : Cloud) (hX : ∀ i, ‖X i‖ = 1) (i : Fin 10) :
    ((columns C (L.cl i)).map (fun col => (rootColumn C L X i col)^2)).sum ≤
      ∑ j, ∑ k, rootedForm C L X i j k := by
  obtain ⟨hK,hq,_,_,htypes,hlens⟩ := certOk_eq C hC
  have hlen (r : ℕ) : ∀ k, (nthD [] (withoutZero C r).blocks k).length ≤ C.K+1 := by
    intro k
    cases k with
    | zero => simpa [withoutZero,nthD] using lensOk_spec _ C.blocks hlens r
    | succ k => simp [withoutZero,nthD]
  have hwidth (j : Fin 10) (hj : j ≠ i) : 1 ≤ (C.iv (L.tyc i j)).2 :=
    (typeOk_eq C _ (typesAll_spec C C.nt htypes _
      (pairChk_eq C L i j (labOk_pair C L hL i j hj.symm)).2.1)).1
  have hn := sform_sum_nonneg (withoutZero C (L.cl i)) hK (hlen _) 0 (fun j : Fin 10 => L.tyc i j)
    X hX i hwidth
  have hs (j k : Fin 10) : rootedForm C L X i j k =
      (if j=i ∨ k=i then 0 else sform (withoutZero C (L.cl i)) 0 (L.tyc i j) (L.tyc i k)
        (inner ℝ (X i) (X j)) (inner ℝ (X i) (X k)) (inner ℝ (X j) (X k))) +
      (if j=i ∨ k=i then 0 else bil (algR ℝ) (L.tyc i j) (L.tyc i k)
        (varR C (L.tyc i j) (inner ℝ (X i) (X j))).T (varR C (L.tyc i k) (inner ℝ (X i) (X k))).T
        (columns C (L.cl i)) / 2^80) := by
    by_cases he : j=i ∨ k=i
    · simp [rootedForm,he]
    · simpa only [rootedForm,if_neg he] using removeZero C hq (L.cl i) (L.tyc i j) (L.tyc i k)
        (inner ℝ (X i) (X j)) (inner ℝ (X i) (X k)) (inner ℝ (X j) (X k))
  simp only [hs, Finset.sum_add_distrib, bilColumns]
  exact le_add_of_nonneg_left hn

/-- The algebraic payment for every column, indexed in its original order. -/
private theorem complete_cols {ι : Type*} (cs : List ι) (z v : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    (cs.map (fun col => z col * v col - (z col)^2 / (4*a))).sum ≤
    a * (cs.map (fun col => (v col)^2)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have paid : z c * v c - (z c)^2/(4*a) ≤ a*(v c)^2 := by
      apply (sub_le_iff_le_add).2
      field_simp
      nlinarith only [sq_nonneg (z c - 2*a*v c)]
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact add_le_add paid ih

abbrev colId (C : Cert) (L : Lab) (i : Fin 10) := Fin (columns C (L.cl i)).length

def paidEdge (C : Cert) (L : Lab) (X : Cloud) (z : ℕ → ℕ → ℝ) (i j : Fin 10) : ℝ :=
  ∑ k : colId C L i, z (L.cl i) k *
    value C (columns C (L.cl i))[k] (L.tyc i j) (inner ℝ (X i) (X j))

def charge (C : Cert) (L : Lab) (z : ℕ → ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ i : Fin 10, ∑ k : colId C L i, (z (L.cl i) k)^2/(4*a)

private theorem complete_indexed {ι : Type*} [Fintype ι] (z v : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    (∑ k, z k * v k) - (∑ k, (z k)^2/(4*a)) ≤ a * ∑ k, (v k)^2 := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  simpa using complete_cols [k] z v ha

private theorem root_linear (C : Cert) (L : Lab) (X : Cloud) (z : ℕ → ℕ → ℝ) (i : Fin 10) :
    (∑ k : colId C L i, z (L.cl i) k * rootColumn C L X i (columns C (L.cl i))[k]) =
    ∑ j, if j=i then 0 else paidEdge C L X z i j := by
  simp only [rootColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => by by_cases he : j=i <;> simp [he,paidEdge]

private theorem root_indexed (C : Cert) (L : Lab) (X : Cloud) (i : Fin 10) :
    (∑ k : colId C L i, (rootColumn C L X i (columns C (L.cl i))[k])^2) =
    ((columns C (L.cl i)).map (fun col => (rootColumn C L X i col)^2)).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem retained_pay (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (X : Cloud) (hX : ∀ i, ‖X i‖ = 1) (z : ℕ → ℕ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∑ i : Fin 10, ∑ j : Fin 10, if j=i then 0 else paidEdge C L X z i j) - charge C L z a ≤
      a * sum3 (rootedForm C L X) := by
  have hr (i : Fin 10) := complete_indexed
    (fun k : colId C L i => z (L.cl i) k)
    (fun k : colId C L i => rootColumn C L X i (columns C (L.cl i))[k]) ha
  have bound (i : Fin 10) := (hr i).trans (mul_le_mul_of_nonneg_left
    ((root_indexed C L X i).le.trans (retained_root C L hC hL X hX i)) ha.le)
  simpa only [root_linear, Finset.sum_sub_distrib, ← Finset.mul_sum, charge, sum3] using
    sum_le_sum (s:=univ) (fun i _ => bound i)

private theorem orderedIncome (f : Fin 10 → Fin 10 → ℝ) :
    (∑ i, ∑ j, if j=i then 0 else f i j) =
      ∑ e ∈ Moments.edges, (f e.1 e.2 + f e.2 e.1) := by
  have symmSum := sum_ne_eq_two_mul_sum_lt (fun i j : Fin 10 => f i j + f j i)
    (fun i j => add_comm _ _)
  have distrib (i j : Fin 10) : (if i ≠ j then f i j + f j i else 0) =
      (if j=i then 0 else f i j) + (if i=j then 0 else f j i) := by
    by_cases he : i=j <;> simp [he,eq_comm]
  simp only [distrib, Finset.sum_add_distrib, Finset.filter_lt_eq_Ioi] at symmSum
  have hswap : (∑ i, ∑ j, if i=j then 0 else f j i) = ∑ i, ∑ j, if j=i then 0 else f i j := sum_comm
  simp only [Moments.edges,Finset.sum_sigma,Finset.sum_add_distrib]
  linarith only [symmSum,hswap]

def certificateMargin (C : Cert) (L : Lab) : ℝ := (tripZ C L : ℝ) / (6*2^40) - 45/2

private theorem sumPot (X : Cloud) (hX : IsConfiguration X) :
    (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, pot (inner ℝ (X i) (X j))) = energy 2 X := by
  have h := Moments.energy_eq_pair_sum 1 hX
  have hp (u : ℝ) : (3/10:ℝ)*(5/(6-3*(1+u))) = pot u := by
    by_cases he : u=1
    · norm_num [he,pot]
    · unfold pot
      field_simp [show 6-3*(1+u)≠0 by intro h; apply he; linarith,
        show 2-2*u≠0 by intro h; apply he; linarith]
      ring
  norm_num [Moments.f] at h
  simp only [Finset.mul_sum,Moments.shiftedDot,hp,Moments.edges,Finset.sum_sigma] at h
  exact h.symm

/-- Pay linear edge prices from the original degree-zero blocks while retaining
a separately established lower bound on the original triangle slacks. -/
theorem cell_price_bound (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (X : Cloud) (hX : IsConfiguration X) (z : ℕ → ℕ → ℝ) {a δ : ℝ} (ha : 0 < a)
    (hδ : 6*δ ≤ CAP.Wsos.dsum3 (triangleSlack C L X))
    (hpen : ∀ i j : Fin 10, i < j → 0 ≤ penR C (L.tyc i j) (inner ℝ (X i) (X j))) :
    (1-a)*Moments.harmonicGap X + a*(certificateMargin C L + δ) +
      (∑ e ∈ Moments.edges, (paidEdge C L X z e.1 e.2 + paidEdge C L X z e.2 e.1)) -
      charge C L z a ≤ Moments.harmonicGap X := by
  have base := cell_identity C L hC hL X hX.1
  have payment := retained_pay C L hC hL X hX.1 z ha
  rw [orderedIncome] at payment
  simp only [Finset.filter_lt_eq_Ioi,Finset.sum_sub_distrib,sumPot X hX] at base
  have hpen₀ : 0 ≤ ∑ i : Fin 10, ∑ j ∈ Ioi i, penR C (L.tyc i j) (inner ℝ (X i) (X j)) :=
    sum_nonneg fun i _ => sum_nonneg fun j hj => hpen i j (mem_Ioi.mp hj)
  unfold certificateMargin Moments.harmonicGap
  nlinarith only [payment,congrArg (a*·) base,mul_le_mul_of_nonneg_left hδ ha.le,mul_nonneg ha.le hpen₀]

#print axioms retained_root
#print axioms cell_price_bound

end Riesz10S3.Ordinary