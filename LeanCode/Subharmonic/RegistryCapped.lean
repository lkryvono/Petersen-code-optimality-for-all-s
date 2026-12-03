import Subharmonic.RegistryS2Data
import Subharmonic.Basic
import RieszProof.MatchingCertOrdered
import Certificates.CellS2.Bound

/-! Restricted MMO slack in the original harmonic coordinates. The new constant
is counted in the original retained-energy identity. Only dots in the capped
cloud are used to prove the sign of the modified triple slack. -/
noncomputable section
namespace Subharmonic
open S3N10 CAP.ThreePoint CAP.Wsos Finset Riesz10S3.HarmonicRetained
open N10Cert.S2
namespace RegistryS2

def CappedPositive : Prop :=
  ∀ s1 s2 s3 : ℝ, 0 ≤ s1 → s1 ≤ 1 → 0 ≤ s2 → s2 ≤ 20/21 → 0 ≤ s3 → s3 ≤ 20/21 →
    gramA (algR ℝ) repriced (repriced.pat 0) s1 s2 s3 ≤ 0 →
      0 ≤ slackA (algR ℝ) repriced (repriced.pat 0) s1 s2 s3

private theorem marked_slack (hp : CappedPositive) (u v t : ℝ)
    (hu : InIv repriced (repriced.pat 0).t1 u)
    (hv : InIv repriced (repriced.pat 0).t2 v)
    (ht : InIv repriced (repriced.pat 0).t3 t)
    (hvc : v ≤ 1/2) (htc : t ≤ 1/2) (hg : 0 ≤ 1 + 2*u*v*t-u^2-v^2-t^2) :
    ((repriced.pat 0).cst : ℝ) / 2^40 ≤ lam repriced (repriced.pat 0) u v t := by
  let C := repriced
  let p := C.pat 0
  have hq : 1 ≤ C.q0 := by decide +kernel
  have hdq : 1 ≤ C.dq := by decide +kernel
  have hq' : (0 : ℝ) < C.q0 := by exact_mod_cast hq
  obtain ⟨w1, l1, m1, n1⟩ := typeOk_eq C p.t1 (by decide +kernel)
  obtain ⟨w2, l2, m2, n2⟩ := typeOk_eq C p.t2 (by decide +kernel)
  obtain ⟨w3, l3, m3, n3⟩ := typeOk_eq C p.t3 (by decide +kernel)
  have hu1 := hu.lt_one hq l1
  have hv1 := hv.lt_one hq l2
  have ht1 := ht.lt_one hq l3
  have hD : 0 < (C.q0-C.q0*u)*(C.q0-C.q0*v)*(C.q0-C.q0*t) := by
    have pos (x : ℝ) (h : x < 1) : 0 < C.q0-C.q0*x := by nlinarith only [mul_pos hq' (sub_pos.mpr h)]
    exact mul_pos (mul_pos (pos u hu1) (pos v hv1)) (pos t ht1)
  have key := hp (loc C p.t1 u) (loc C p.t2 v) (loc C p.t3 t) (hu.loc w1).1 (hu.loc w1).2
    (hv.loc w2).1 (by change (100*v-(-90:ℤ))/147 ≤ (20/21:ℝ); push_cast; linarith)
    (ht.loc w3).1 (by change (100*t-(-90:ℤ))/147 ≤ (20/21:ℝ); push_cast; linarith) (by
      rw [gramA_eq C p u v t w1 w2 w3]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) hg)) hD.le)
  rw [slackA_eq C hq hdq p u v t hu1 hv1 ht1 w1 w2 w3
    (fun hc => by rw [hc]; exact ⟨m1,n1⟩) (fun hc => by rw [hc]; exact ⟨m2,n2⟩)
    (fun hc => by rw [hc]; exact ⟨m3,n3⟩)] at key
  have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (SS_pos C hq hdq)) hD
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left pos).mp key)

private theorem marked_order : ∀ i j k : Fin 10, i<j → j<k → lab.ptc i j k = 0 →
    ordChk lab (repriced.pat 0) i j k = true := by decide +kernel

private theorem rootedGo_same (β γ : ℕ) (a b c : List ℝ) (bs : List (List (List (List ℤ)))) (k : ℕ) :
    rootedGo (algR ℝ) repriced β γ a b c bs k = rootedGo (algR ℝ) cert β γ a b c bs k := by
  induction bs generalizing k with
  | nil => rfl
  | cons _ _ ih => simp only [S3N10.rootedGo, ih]; rfl

private theorem form_same (r β γ : ℕ) (u v t : ℝ) :
    sform repriced r β γ u v t = sform cert r β γ u v t := by
  unfold sform rootedA
  rw [rootedGo_same]
  rfl

private theorem psi_same (r s : ℕ) (u : ℝ) : S3N10.psi repriced r s u = S3N10.psi cert r s u := by
  simp only [S3N10.psi, form_same]
  rfl

private theorem rooted_same (X : Cloud) : rootedForm repriced lab X = rootedForm cert lab X := by
  funext i j k
  simp only [rootedForm, form_same]

private theorem share_same (X : Cloud) : edgeShare repriced lab X = edgeShare cert lab X := by
  funext i j k
  exact psi_same _ _ _

private theorem sorted_nonnegative (hp : CappedPositive) {X : Cloud} (hu : UnitCloud X) (hc : Capped X)
    (hi : InCell 100 (ivS (-90,-86) (-90,57) (-90,57)) X)
    (i j k : Fin 10) (hij : i<j) (hjk : j<k) : 0 ≤ triangleSlack repriced lab X i j k := by
  have hik := hij.trans hjk
  have hI := inIv_of_inCell cert lab 100 (ivS (-90,-86) (-90,57) (-90,57)) (by decide +kernel) X hi
  have hlt := (triChk_eq cert lab i j k (labOk_tri cert lab lab_ok i j k hij hjk)).1
  change lab.ptc i j k < 3 at hlt
  by_cases h0 : lab.ptc i j k = 0
  · obtain ⟨c1,c2,c3,t1,t2,t3,s1,s2,s3⟩ := ordChk_eq lab _ i j k (marked_order i j k hij hjk h0)
    have cap {a b : Fin 10} (hab : a ≠ b) : inner ℝ (X a) (X b) ≤ 1/2 := by
      have h := hc a b hab
      unfold z at h
      linarith
    have key := marked_slack hp _ _ _ (t1 ▸ hI i j hij.ne) (t2 ▸ hI i k hik.ne) (t3 ▸ hI j k hjk.ne)
      (cap hik.ne) (cap hjk.ne) (gram3_nonneg (hu i) (hu j) (hu k))
    have ty (a b : Fin 10) (hne : a ≠ b) : lab.tyc b a = lab.tyc a b :=
      (pairChk_eq cert lab a b (labOk_pair cert lab lab_ok a b hne)).1
    unfold triangleSlack tripleValue rootedForm edgeShare
    rw [h0]
    unfold lam at key
    rw [← c1, ← c2, ← c3, ← t1, ← t2, ← t3, ← s1, ← s2, ← s3] at key
    simp only [hij.ne, hij.ne', hjk.ne, hjk.ne', hik.ne, hik.ne', or_self, if_false,
      ty i j hij.ne, ty i k hik.ne, ty j k hjk.ne,
      show inner ℝ (X j) (X i) = inner ℝ (X i) (X j) from real_inner_comm _ _,
      show inner ℝ (X k) (X i) = inner ℝ (X i) (X k) from real_inner_comm _ _,
      show inner ℝ (X k) (X j) = inner ℝ (X j) (X k) from real_inner_comm _ _]
    exact sub_nonneg.mpr key
  · have hold := (cell_terms_nonnegative cert lab cert_ok lab_ok slack_all X hu hI).2 i j k ⟨hij.ne,hik.ne,hjk.ne⟩
    unfold triangleSlack at hold ⊢
    rw [rooted_same, share_same]
    obtain hone | htwo : lab.ptc i j k = 1 ∨ lab.ptc i j k = 2 := by omega
    · rw [hone] at hold ⊢
      exact hold
    · rw [htwo] at hold ⊢
      exact hold

end RegistryS2

theorem s2_margin_of_capped (hp : RegistryS2.CappedPositive)
    {X : Cloud} (hu : UnitCloud X) (hc : Capped X)
    (hi : InCell 100 (ivS (-90,-86) (-90,57) (-90,57)) X) : 9/20000 < H X := by
  let C := RegistryS2.repriced
  have hC : certOk C = true := by decide +kernel
  have hL : labOk C lab = true := by decide +kernel
  have retained := cell_identity C lab hC hL X hu
  simp only [penR_zero C (show C.pen = [] from rfl), sub_zero, ← energyE_eq_pot X hu,
    sum_triangleSlack C lab hL X] at retained
  have hr : 0 ≤ sum3 (rootedForm C lab X) := by
    rw [RegistryS2.rooted_same]
    exact sum_nonneg (fun i _ => (cell_terms_nonnegative cert lab cert_ok lab_ok slack_all X hu
      (inIv_of_inCell cert lab 100 (ivS (-90,-86) (-90,57) (-90,57)) (by decide +kernel) X hi)).1 i)
  have hs : 0 ≤ ∑ i, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j, triangleSlack C lab X i j k :=
    sum_nonneg (fun i _ => sum_nonneg (fun j hj => sum_nonneg (fun k hk =>
      RegistryS2.sorted_nonnegative hp hu hc hi i j k (mem_Ioi.mp hj) (mem_Ioi.mp hk))))
  have hiZ : (45*10000+9 : ℤ) * (6*2^40) < 20000 * tripZ C lab := by decide +kernel
  have hiR := (Int.cast_lt (R := ℝ)).mpr hiZ
  push_cast at hiR
  unfold H
  linarith only [retained, hr, hs, hiR]

end Subharmonic
