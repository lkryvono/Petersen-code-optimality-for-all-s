import S3N10.Typed

/-! An identity for the original harmonic certificates before dropping
the nonnegative rooted forms and triangle slacks. -/

namespace Riesz10S3
namespace HarmonicRetained
open CAP.Wsos CAP.ThreePoint S3N10 Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tripleValue (S P : ι → ι → ι → ℝ) (i j k : ι) : ℝ :=
  P i j k + P i k j + P j k i - 2 * (S i j k + S j i k + S k i j)

/-- The bookkeeping behind the original typed sum preserves the rooted
sum exactly. This identity applies to arbitrary signed entries. -/
theorem typed_identity (S P : ι → ι → ι → ℝ) (H : ι → ι → ℝ)
    (hshare : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then P i j k else 0)
      = H i j - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i)) :
    dsum3 (tripleValue S P) + 6 * sum3 S =
      3 * (∑ i, ∑ j, if i ≠ j then H i j else 0) + 6 * ∑ i, S i i i := by
  have values : dsum3 (tripleValue S P) = 3 * dsum3 P - 6 * dsum3 S := by
    have rearrange : tripleValue S P = fun i j k => P i j k + (P i k j + (P j k i +
        ((-2) * S i j k + ((-2) * S j i k + (-2) * S k i j)))) := by
      funext i j k
      unfold tripleValue
      ring
    rw [rearrange, dsum3_add, dsum3_add, dsum3_add, dsum3_add, dsum3_add, dsum3_smul,
      dsum3_smul, dsum3_smul, dsum3_swap23 P, dsum3_231 P, dsum3_swap12 S, dsum3_312 S]
    ring
  let diagonals := ∑ i, ∑ j, if i ≠ j then S i i j + S i j i + S i j j else 0
  have shares : dsum3 P = (∑ i, ∑ j, if i ≠ j then H i j else 0) - 2 * diagonals := by
    have a : dsum3 P = ∑ i, ∑ j, if i ≠ j then
        H i j - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) else 0 := by
      unfold dsum3 sum3
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j; simp [Distinct3]
      · rw [if_pos h, ← hshare i j h]
        refine sum_congr rfl fun k _ => ?_
        exact if_congr ⟨fun ⟨_, h₁, h₂⟩ => ⟨h₁,h₂⟩, fun ⟨h₁,h₂⟩ => ⟨h,h₁,h₂⟩⟩ rfl rfl
    have b : (∑ i, ∑ j, if i ≠ j then S j j i + S j i j + S j i i else 0) = diagonals := by
      unfold diagonals
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr ne_comm rfl rfl
    have distribute : ∀ i j, (if i ≠ j then H i j -
        (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) else 0) =
        (if i ≠ j then H i j else 0) - (if i ≠ j then S i i j + S i j i + S i j j else 0) -
        (if i ≠ j then S j j i + S j i j + S j i i else 0) := fun i j => by split_ifs <;> ring
    rw [a]
    simp only [distribute, sum_sub_distrib, b]
    change _ - diagonals - diagonals = _
    ring
  have repeated : sum3 S = dsum3 S + diagonals + ∑ i, S i i i := by
    have d : diagonals = (∑ i, ∑ j, if i ≠ j then S i j j else 0) +
        (∑ i, ∑ j, if i ≠ j then S i i j else 0) + (∑ i, ∑ j, if i ≠ j then S i j i else 0) := by
      unfold diagonals
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [sum3_split, d]
    unfold dsum3
    ring
  linarith

def rootedForm (C : Cert) (L : Lab) (x : Fin 10 → E4) (i j k : Fin 10) : ℝ :=
  if j = i ∨ k = i then 0 else
    sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j))
      (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))

def edgeShare (C : Cert) (L : Lab) (x : Fin 10 → E4) (i j k : Fin 10) : ℝ :=
  psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j))

def triangleSlack (C : Cert) (L : Lab) (x : Fin 10 → E4) (i j k : Fin 10) : ℝ :=
  tripleValue (rootedForm C L x) (edgeShare C L x) i j k -
    ((C.pat (L.ptc i j k)).cst : ℝ) / 2^40

/-- Expansion in the original harmonic certificate's own coordinates.
The ordered triple sum counts each unordered triple six times. -/
theorem cell_identity (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (x : Fin 10 → E4) (hx : ∀ i, ‖x i‖ = 1) :
    6 * (∑ i : Fin 10, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)))) =
      (tripZ C L : ℝ) / 2^40 + dsum3 (triangleSlack C L x) + 6 * sum3 (rootedForm C L x) := by
  obtain ⟨hK, hq0, hdq, hns, htypes, hlens⟩ := certOk_eq C hC
  have hpair : ∀ i j : Fin 10, i ≠ j → pairChk C L i j = true := labOk_pair C L hL
  have hty : ∀ i j : Fin 10, i ≠ j → L.tyc j i = L.tyc i j := fun i j hij =>
    (pairChk_eq C L i j (hpair i j hij)).1
  have htok : ∀ i j : Fin 10, i ≠ j → typeOk C (L.tyc i j) = true := fun i j hij =>
    typesAll_spec C C.nt htypes _ (pairChk_eq C L i j (hpair i j hij)).2.1
  have hsymm : ∀ i j : Fin 10, inner ℝ (x j) (x i) = inner ℝ (x i) (x j) := fun i j => real_inner_comm _ _
  have hself : ∀ i : Fin 10, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  obtain ⟨S, hSdef⟩ : ∃ S : Fin 10 → Fin 10 → Fin 10 → ℝ, S = fun (i j k : Fin 10) =>
      if j = i ∨ k = i then 0 else
        sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
          (inner ℝ (x j) (x k)) := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : Fin 10 → Fin 10 → Fin 10 → ℝ, Pp = fun (i j k : Fin 10) =>
      psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Fin 10 → Fin 10 → ℝ, H = fun (i j : Fin 10) =>
      pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  have hS0 : ∀ i j k, (j = i ∨ k = i) → S i j k = 0 := by
    intro i j k h
    rw [hSdef]
    exact if_pos h
  have hS1 : ∀ i j k, j ≠ i → k ≠ i → S i j k
      = sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
        (inner ℝ (x j) (x k)) := by
    intro i j k hj hk
    rw [hSdef]
    exact if_neg (not_or.mpr ⟨hj, hk⟩)
  have hP1 : ∀ i j k, Pp i j k = psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := by
    intro i j k
    rw [hPdef]
  have hshare : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      = H i j - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) := by
    intro i j hij
    obtain ⟨-, -, hcl, hsd, hcn⟩ := pairChk_eq C L i j (hpair i j hij)
    obtain ⟨-, -, hm, -⟩ := typeOk_eq C _ (htok i j hij)
    have hH : H i j = pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)) := by
      rw [hHdef]
    rw [hS0 i i j (Or.inl rfl), hS0 i j i (Or.inr rfl), hS0 j j i (Or.inl rfl), hS0 j i j (Or.inr rfl),
      hS1 i j j (Ne.symm hij) (Ne.symm hij), hS1 j i i hij hij, hself, hself, hsymm i j, hty i j hij, hH]
    have e : ∀ k, (if i ≠ k ∧ j ≠ k then Pp i j k else 0)
        = (if i ≠ k ∧ j ≠ k then (fun s => psi C (L.tyc i j) s (inner ℝ (x i) (x j))) (L.sdc i j k) else 0) := by
      intro k
      rw [hP1]
    rw [sum_congr rfl (fun k _ => e k),
      sum_third C (L.tyc i j) (fun k : Fin 10 => L.sdc i j k) i j
        (fun k hki hkj => (hsd k k.isLt (fun h => hki (Fin.ext h)) (fun h => hkj (Fin.ext h))).1)
        (fun s hs => by
          rw [← hcn s hs, ← cnt_fin]
          congr 1
          ext k
          rw [mem_filter, mem_filter]
          constructor
          · rintro ⟨hu, h1, h2, h3⟩
            exact ⟨hu, (third_iff i j k (L.sdc i j k) s).mpr
              ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), h3⟩⟩
          · rintro ⟨hu, h⟩
            obtain ⟨h1, h2, h3⟩ := (third_iff i j k (L.sdc i j k) s).mp h
            exact ⟨hu, fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h), h3⟩)
        (fun s => psi C (L.tyc i j) s (inner ℝ (x i) (x j))),
      share_eq C _ _ hns hm]
    rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      ring
    · rw [h1, h2]
      ring
  have hdiag : ∑ i, S i i i = 0 := sum_eq_zero fun i _ => hS0 i i i (Or.inl rfl)
  have hHsym : ∀ i j, H i j = H j i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hHdef]
      show pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j))
        = pot (inner ℝ (x j) (x i)) - penR C (L.tyc j i) (inner ℝ (x j) (x i))
      rw [hsymm i j, hty i j hij]
  have combined := typed_identity S Pp H hshare
  rw [hdiag, sum_ne_eq_two_mul_sum_lt H hHsym, hHdef] at combined
  have hS : S = rootedForm C L x := hSdef
  have hP : Pp = edgeShare C L x := hPdef
  rw [hS, hP] at combined
  have decompose : tripleValue (rootedForm C L x) (edgeShare C L x) =
      fun i j k : Fin 10 =>
        ((C.pat (L.ptc i j k)).cst : ℝ) / 2^40 + triangleSlack C L x i j k := by
    funext i j k
    unfold triangleSlack
    ring
  rw [decompose, dsum3_add, tripZ_eq] at combined
  linarith


/-- Feasibility of the actual labeled dots gives each individual slack,
and unit vectors give nonnegativity of each complete rooted form. -/
theorem cell_terms_nonnegative (C : Cert) (L : Lab) (hC : certOk C = true) (hL : labOk C L = true)
    (hS : ∀ q, q < C.pats.length → SlackHolds C (C.pat q)) (x : Fin 10 → E4)
    (hx : ∀ i, ‖x i‖ = 1)
    (hI : ∀ i j : Fin 10, i ≠ j → InIv C (L.tyc i j) (inner ℝ (x i) (x j))) :
    (∀ i, 0 ≤ ∑ j, ∑ k, rootedForm C L x i j k) ∧
    ∀ i j k, Distinct3 i j k → 0 ≤ triangleSlack C L x i j k := by
  obtain ⟨hK, hq0, hdq, hns, htypes, hlens⟩ := certOk_eq C hC
  have hlen := lensOk_spec (C.K + 1) C.blocks hlens
  have hpair : ∀ i j : Fin 10, i ≠ j → pairChk C L i j = true := labOk_pair C L hL
  have htri : ∀ i j k : Fin 10, i < j → j < k → triChk C L i j k = true := labOk_tri C L hL
  have hty : ∀ i j : Fin 10, i ≠ j → L.tyc j i = L.tyc i j := fun i j hij =>
    (pairChk_eq C L i j (hpair i j hij)).1
  have htok : ∀ i j : Fin 10, i ≠ j → typeOk C (L.tyc i j) = true := fun i j hij =>
    typesAll_spec C C.nt htypes _ (pairChk_eq C L i j (hpair i j hij)).2.1
  have hsymm : ∀ i j : Fin 10, inner ℝ (x j) (x i) = inner ℝ (x i) (x j) := fun i j => real_inner_comm _ _
  have hself : ∀ i : Fin 10, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  -- the patterns of the triples
  have hpt : ∀ i j k : Fin 10, Distinct3 i j k →
      L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k := by
    refine tri_cases (P := fun i j k => L.ptc j i k = L.ptc i j k ∧ L.ptc i k j = L.ptc i j k) ?_
    intro a b c hab hbc
    obtain ⟨-, ⟨e1, e2, e3, e4, e5⟩, -⟩ := triChk_eq C L a b c (htri a b c hab hbc)
    exact ⟨⟨e2, e1⟩, ⟨e4.trans e1.symm, e1.symm⟩, ⟨e2.symm, e3.trans e2.symm⟩,
      ⟨e5.trans e3.symm, e2.trans e3.symm⟩, ⟨e1.trans e4.symm, e5.trans e4.symm⟩,
      ⟨e3.trans e5.symm, e4.trans e5.symm⟩⟩
  -- the three families of `typed_sum`
  obtain ⟨S, hSdef⟩ : ∃ S : Fin 10 → Fin 10 → Fin 10 → ℝ, S = fun (i j k : Fin 10) =>
      if j = i ∨ k = i then 0 else
        sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
          (inner ℝ (x j) (x k)) := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : Fin 10 → Fin 10 → Fin 10 → ℝ, Pp = fun (i j k : Fin 10) =>
      psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Fin 10 → Fin 10 → ℝ, H = fun (i j : Fin 10) =>
      pot (inner ℝ (x i) (x j)) - penR C (L.tyc i j) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  have hS0 : ∀ i j k, (j = i ∨ k = i) → S i j k = 0 := by
    intro i j k h
    rw [hSdef]
    exact if_pos h
  have hS1 : ∀ i j k, j ≠ i → k ≠ i → S i j k
      = sform C (L.cl i) (L.tyc i j) (L.tyc i k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k))
        (inner ℝ (x j) (x k)) := by
    intro i j k hj hk
    rw [hSdef]
    exact if_neg (not_or.mpr ⟨hj, hk⟩)
  have hSsym : ∀ i j k, S i k j = S i j k := by
    intro i j k
    by_cases h : j = i ∨ k = i
    · rw [hS0 i j k h, hS0 i k j h.symm]
    · obtain ⟨hj, hk⟩ := not_or.mp h
      rw [hS1 i j k hj hk, hS1 i k j hk hj, sform_comm, hsymm j k]
  have hP1 : ∀ i j k, Pp i j k = psi C (L.tyc i j) (L.sdc i j k) (inner ℝ (x i) (x j)) := by
    intro i j k
    rw [hPdef]
  have hPsym : ∀ i j k, Distinct3 i j k → Pp j i k = Pp i j k := by
    intro i j k ⟨hij, hik, hjk⟩
    rw [hP1, hP1, hty i j hij,
      ((pairChk_eq C L i j (hpair i j hij)).2.2.2.1 k k.isLt (fun h => hik (Fin.ext h.symm))
        (fun h => hjk (Fin.ext h.symm))).2, hsymm]
  -- positivity
  have hpos : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k := by
    intro i
    rw [hSdef]
    exact sform_sum_nonneg C hK hlen (L.cl i) (fun j : Fin 10 => L.tyc i j) x hx i
      (fun j hj => (typeOk_eq C _ (htok i j (Ne.symm hj))).1)
  -- the inequalities of the patterns
  have hlam : ∀ i j k : Fin 10, Distinct3 i j k → ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40
      ≤ Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) := by
    obtain ⟨F, hFdef⟩ : ∃ F : Fin 10 → Fin 10 → Fin 10 → ℝ, F = fun i j k =>
        if Distinct3 i j k then Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) else 0 :=
      ⟨_, rfl⟩
    obtain ⟨c, hcdef⟩ : ∃ c : Fin 10 → Fin 10 → Fin 10 → ℝ, c = fun (i j k : Fin 10) =>
        if Distinct3 i j k then ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40 else 0 := ⟨_, rfl⟩
    have hF1 : ∀ i j k, Distinct3 i j k →
        F i j k = Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) := by
      intro i j k hd
      rw [hFdef]
      exact if_pos hd
    have hF0 : ∀ i j k, ¬ Distinct3 i j k → F i j k = 0 := by
      intro i j k hd
      rw [hFdef]
      exact if_neg hd
    have hc1 : ∀ i j k, Distinct3 i j k → c i j k = ((C.pat (L.ptc i j k)).cst : ℝ) / 2 ^ 40 := by
      intro i j k hd
      rw [hcdef]
      exact if_pos hd
    have hc0 : ∀ i j k, ¬ Distinct3 i j k → c i j k = 0 := by
      intro i j k hd
      rw [hcdef]
      exact if_neg hd
    have hF12 : ∀ i j k, F j i k = F i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hF1 i j k hd, hF1 j i k ((distinct3_swap12 i j k).mpr hd), hPsym i j k hd, hSsym k i j]
        ring
      · rw [hF0 i j k hd, hF0 j i k (fun h => hd ((distinct3_swap12 i j k).mp h))]
    have hF23 : ∀ i j k, F i k j = F i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hF1 i j k hd, hF1 i k j ((distinct3_swap23 i j k).mpr hd),
          hPsym j k i ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩, hSsym i j k]
        ring
      · rw [hF0 i j k hd, hF0 i k j (fun h => hd ((distinct3_swap23 i j k).mp h))]
    have hc12 : ∀ i j k, c j i k = c i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hc1 i j k hd, hc1 j i k ((distinct3_swap12 i j k).mpr hd), (hpt i j k hd).1]
      · rw [hc0 i j k hd, hc0 j i k (fun h => hd ((distinct3_swap12 i j k).mp h))]
    have hc23 : ∀ i j k, c i k j = c i j k := by
      intro i j k
      by_cases hd : Distinct3 i j k
      · rw [hc1 i j k hd, hc1 i k j ((distinct3_swap23 i j k).mpr hd), (hpt i j k hd).2]
      · rw [hc0 i j k hd, hc0 i k j (fun h => hd ((distinct3_swap23 i j k).mp h))]
    -- an ordering that has the data of its pattern
    have hord : ∀ q : ℕ, SlackHolds C (C.pat q) → ∀ a b d : Fin 10, Distinct3 a b d →
        ordChk L (C.pat q) a b d = true → ((C.pat q).cst : ℝ) / 2 ^ 40 ≤ F a b d := by
      intro q hq a b d hd ho
      obtain ⟨hab, had, hbd⟩ := hd
      obtain ⟨c1, c2, c3, t1, t2, t3, s1, s2, s3⟩ := ordChk_eq L (C.pat q) a b d ho
      have key := hq (inner ℝ (x a) (x b)) (inner ℝ (x a) (x d)) (inner ℝ (x b) (x d))
        (by rw [← t1]; exact hI a b hab) (by rw [← t2]; exact hI a d had) (by rw [← t3]; exact hI b d hbd)
        (gram3_nonneg (hx a) (hx b) (hx d))
      unfold lam at key
      rw [← c1, ← c2, ← c3, ← t1, ← t2, ← t3, ← s1, ← s2, ← s3] at key
      rw [hF1 a b d ⟨hab, had, hbd⟩, hS1 a b d (Ne.symm hab) (Ne.symm had), hS1 b a d hab (Ne.symm hbd),
        hS1 d a b had hbd, hP1, hP1, hP1, hty a b hab, hty a d had, hty b d hbd, hsymm a b, hsymm a d, hsymm b d]
      exact key
    have hsorted : ∀ i j k, i < j → j < k → c i j k ≤ F i j k := by
      intro i j k hij hjk
      have hik := lt_trans hij hjk
      have hd : Distinct3 i j k := ⟨ne_of_lt hij, ne_of_lt hik, ne_of_lt hjk⟩
      obtain ⟨hlt, -, hor⟩ := triChk_eq C L i j k (htri i j k hij hjk)
      rw [hc1 i j k hd]
      have hq := hS _ hlt
      rcases hor with h | h | h | h | h | h
      · exact hord _ hq i j k hd h
      · have := hord _ hq i k j ⟨hd.2.1, hd.1, hd.2.2.symm⟩ h
        rwa [hF23 i j k] at this
      · have := hord _ hq j i k ⟨hd.1.symm, hd.2.2, hd.2.1⟩ h
        rwa [hF12 i j k] at this
      · have := hord _ hq j k i ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩ h
        rwa [hF23 j i k, hF12 i j k] at this
      · have := hord _ hq k i j ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩ h
        rwa [hF12 i k j, hF23 i j k] at this
      · have := hord _ hq k j i ⟨hd.2.2.symm, hd.2.1.symm, hd.1.symm⟩ h
        rwa [hF23 k i j, hF12 i k j, hF23 i j k] at this
    intro i j k hd
    have := sym_le F c hF12 hF23 hc12 hc23 hsorted i j k hd
    rwa [hc1 i j k hd, hF1 i j k hd] at this
  have hroot : S = rootedForm C L x := hSdef
  have hprice : Pp = edgeShare C L x := hPdef
  rw [hroot] at hpos
  rw [hroot,hprice] at hlam
  exact ⟨hpos, fun i j k hd => sub_nonneg.mpr (hlam i j k hd)⟩

end
end HarmonicRetained
end Riesz10S3
