import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith

/-! Repeated Rolle and the sign of the interpolation error in Appendix C.2. -/

noncomputable section
namespace Riesz10S3.Tail
open Set Filter Real Topology

private abbrev RolleOn (f : ℝ → ℝ) := ∀ {a b : ℝ}, 0 ≤ a → a < b → b < 6 →
  f a = 0 → f b = 0 → ∃ c, a < c ∧ c < b ∧ deriv f c = 0

private theorem rolleOn_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ico 0 6)) : RolleOn f := by
  intro a b ha hab hb hfa hfb
  obtain ⟨c, hc, hzero⟩ := exists_deriv_eq_zero hab
    (hf.mono (fun z hz => ⟨ha.trans hz.1, hz.2.trans_lt hb⟩)) (hfa.trans hfb.symm)
  exact ⟨c, hc.1, hc.2, hzero⟩

/-- Three distinct interior roots are impossible. -/
def NoThree (f : ℝ → ℝ) := ∀ {a b c : ℝ}, 0 < a → a < b → b < c → c < 6 →
  f a = 0 → f b = 0 → f c = 0 → False

private abbrev NoFour (f : ℝ → ℝ) := ∀ {a b c d : ℝ}, 0 < a → a < b → b < c → c < d → d < 6 →
  f a = 0 → f b = 0 → f c = 0 → f d = 0 → False

private abbrev NoFive (f : ℝ → ℝ) := ∀ {a b c d e : ℝ}, 0 < a → a < b → b < c → c < d → d < e → e < 6 →
  f a = 0 → f b = 0 → f c = 0 → f d = 0 → f e = 0 → False

private theorem noFour_of_noThree {f : ℝ → ℝ} (hR : RolleOn f) (h3 : NoThree (deriv f)) :
    NoFour f := by
  intro a b c d ha hab hbc hcd hd za zb zc zd
  obtain ⟨u, hau, hub, zu⟩ := hR ha.le hab (by linarith) za zb
  obtain ⟨v, hbv, hvc, zv⟩ := hR (by linarith) hbc (by linarith) zb zc
  obtain ⟨w, hcw, hwd, zw⟩ := hR (by linarith) hcd hd zc zd
  exact h3 (ha.trans hau) (hub.trans hbv) (hvc.trans hcw) (hwd.trans hd) zu zv zw

private theorem noFive_of_noFour {f : ℝ → ℝ} (hR : RolleOn f) (h4 : NoFour (deriv f)) :
    NoFive f := by
  intro a b c d e ha hab hbc hcd hde he za zb zc zd ze
  obtain ⟨u, hau, hub, zu⟩ := hR ha.le hab (by linarith) za zb
  obtain ⟨v, hbv, hvc, zv⟩ := hR (by linarith) hbc (by linarith) zb zc
  obtain ⟨w, hcw, hwd, zw⟩ := hR (by linarith) hcd (by linarith) zc zd
  obtain ⟨y, hdy, hye, zy⟩ := hR (by linarith) hde he zd ze
  exact h4 (ha.trans hau) (hub.trans hbv) (hvc.trans hcw) (hwd.trans hdy) (hye.trans he) zu zv zw zy

private theorem roots_at_contacts {f : ℝ → ℝ} (hR : RolleOn f)
    (h5 : NoFive (deriv f)) (z0 : f 0 = 0) (z1 : f 1 = 0) (zr : f (7/2) = 0)
    (d1 : deriv f 1 = 0) (dr : deriv f (7/2) = 0)
    {x : ℝ} (hx : x ∈ Ioo 0 6) (hfx : f x = 0) : x = 1 ∨ x = 7/2 := by
  obtain ⟨u, hu0, hu1, hdu⟩ := hR (a := 0) (by norm_num) (by norm_num) (by norm_num) z0 z1
  obtain ⟨v, hv1, hvr, hdv⟩ := hR (by norm_num) (by norm_num) (by norm_num) z1 zr
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨a, ha, hax, hda⟩ := hR (by norm_num) hx.1 hx.2 z0 hfx
    obtain ⟨b, hxb, hb, hdb⟩ := hR hx.1.le h (by norm_num) hfx z1
    exact False.elim (h5 ha (hax.trans hxb) hb hv1 hvr (by norm_num) hda hdb d1 hdv dr)
  · exact Or.inl h
  · rcases lt_trichotomy x (7/2) with hr | hr | hr
    · obtain ⟨a, ha, hax, hda⟩ := hR (by norm_num) h hx.2 z1 hfx
      obtain ⟨b, hxb, hb, hdb⟩ := hR hx.1.le hr (by norm_num) hfx zr
      exact False.elim (h5 hu0 hu1 ha (hax.trans hxb) hb (by norm_num) hdu d1 hda hdb dr)
    · exact Or.inr hr
    · obtain ⟨a, ha, hax, hda⟩ := hR (by norm_num) hr hx.2 zr hfx
      exact False.elim (h5 hu0 hu1 hv1 hvr ha (hax.trans hx.2) hdu d1 hdv dr hda)

private theorem simple_second_contacts {f : ℝ → ℝ} (hR : RolleOn f) (hD : RolleOn (deriv f))
    (h4 : NoFour (deriv (deriv f))) (z0 : f 0 = 0) (z1 : f 1 = 0) (zr : f (7/2) = 0)
    (d1 : deriv f 1 = 0) (dr : deriv f (7/2) = 0) :
    deriv (deriv f) 1 ≠ 0 ∧ deriv (deriv f) (7/2) ≠ 0 := by
  obtain ⟨u, hu0, hu1, hdu⟩ := hR (by norm_num) (by norm_num) (by norm_num) z0 z1
  obtain ⟨v, hv1, hvr, hdv⟩ := hR (by norm_num) (by norm_num) (by norm_num) z1 zr
  obtain ⟨a, hau, ha1, hda⟩ := hD hu0.le hu1 (by norm_num) hdu d1
  obtain ⟨b, hb1, hbv, hdb⟩ := hD (by norm_num) hv1 (by linarith) d1 hdv
  obtain ⟨c, hcv, hcr, hdc⟩ := hD (by linarith) hvr (by norm_num) hdv dr
  exact ⟨fun e => h4 (hu0.trans hau) ha1 hb1 (hbv.trans hcv) (by linarith) hda e hdb hdc,
    fun e => h4 (hu0.trans hau) (ha1.trans hb1) (hbv.trans hcv) hcr (by norm_num) hda hdb hdc e⟩

private theorem sign_interval {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo a b))
    (hz : ∀ x ∈ Ioo a b, f x ≠ 0) (hp : ∃ y ∈ Ioo a b, 0 < f y) :
    ∀ x ∈ Ioo a b, 0 < f x := by
  obtain ⟨y, hy, hfy⟩ := hp
  intro x hx
  by_contra! h
  obtain ⟨z, hmem, heq⟩ := isPreconnected_Ioo.intermediate_value hx hy hf
    (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨h, hfy.le⟩)
  exact hz z hmem heq

private theorem left_positive {a c b : ℝ} {f : ℝ → ℝ} (hac : a < c) (hcb : c < b)
    (hc : ContinuousAt f c) (hleft : ContinuousOn f (Ioo a c))
    (hz : ∀ x ∈ Ioo a c, f x ≠ 0) (h0 : f c = 0) (hd : deriv f c = 0)
    (hdd : deriv (deriv f) c ≠ 0) (hright : ∀ x ∈ Ioo c b, 0 < f x) :
    ∀ x ∈ Ioo a c, 0 < f x := by
  apply sign_interval hleft hz
  rcases lt_or_gt_of_ne hdd with hneg | hpos
  · have hm : ∀ᶠ x in 𝓝[>] c, f x ≤ f c := nhdsWithin_le_nhds (isLocalMax_of_deriv_deriv_neg hneg hd hc)
    obtain ⟨x, hx, hxc⟩ := (hm.and (Ioo_mem_nhdsGT hcb)).exists
    exact False.elim ((hright x hxc).not_ge (h0 ▸ hx))
  · have hm : ∀ᶠ x in 𝓝[<] c, f c ≤ f x := nhdsWithin_le_nhds (isLocalMin_of_deriv_deriv_pos hpos hd hc)
    obtain ⟨x, hx, hxc⟩ := (hm.and (Ioo_mem_nhdsLT hac)).exists
    exact ⟨x, hxc, lt_of_le_of_ne (h0 ▸ hx) (hz x hxc).symm⟩

/-- A residual with the prescribed simple and double contacts has positive sign
away from the contacts if its third derivative has at most two interior
zeros and it is positive somewhere to the right of the last contact. -/
theorem sign_from_contacts {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 6)) (hf' : ContinuousOn (deriv f) (Ico 0 6))
    (hf'' : ContinuousOn (deriv (deriv f)) (Ico 0 6))
    (h3 : NoThree (deriv (deriv (deriv f))))
    (z0 : f 0 = 0) (z1 : f 1 = 0) (zr : f (7/2) = 0)
    (d1 : deriv f 1 = 0) (dr : deriv f (7/2) = 0)
    (hp : ∃ y ∈ Ioo (7/2) 6, 0 < f y) :
    ∀ x ∈ Ico 0 6, 0 ≤ f x ∧ (f x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 7/2) := by
  have hR : RolleOn f := rolleOn_of_cont hf
  have hD : RolleOn (deriv f) := rolleOn_of_cont hf'
  have h4 : NoFour (deriv (deriv f)) := noFour_of_noThree (rolleOn_of_cont hf'') h3
  have h5 : NoFive (deriv f) := noFive_of_noFour hD h4
  have hroot {x : ℝ} := @roots_at_contacts f hR h5 z0 z1 zr d1 dr x
  have hs := simple_second_contacts hR hD h4 z0 z1 zr d1 dr
  have hcont {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 6) : ContinuousOn f (Ioo a b) :=
    hf.mono (fun z hz => ⟨ha.trans hz.1.le, hz.2.trans_le hb⟩)
  have hz_r : ∀ x ∈ Ioo (7/2) 6, f x ≠ 0 := by
    rintro x ⟨hx, hx6⟩ hx0
    rcases hroot (x := x) ⟨by linarith, hx6⟩ hx0 with e | e <;> linarith
  have hz_m : ∀ x ∈ Ioo 1 (7/2), f x ≠ 0 := by
    rintro x ⟨hx, hxr⟩ hx0
    rcases hroot (x := x) ⟨by linarith, by linarith⟩ hx0 with e | e <;> linarith
  have hz_l : ∀ x ∈ Ioo 0 1, f x ≠ 0 := by
    rintro x ⟨hx, hx1⟩ hx0
    rcases hroot (x := x) ⟨hx, by linarith⟩ hx0 with e | e <;> linarith
  have pos_r := sign_interval (hcont (by norm_num) le_rfl) hz_r hp
  have hc {c : ℝ} (h0 : 0 < c) (h6 : c < 6) : ContinuousAt f c :=
    hf.continuousAt (Ico_mem_nhds h0 h6)
  have pos_m := left_positive (by norm_num) (by norm_num) (hc (by norm_num) (by norm_num))
    (hcont (by norm_num) (by norm_num)) hz_m zr dr hs.2 pos_r
  have pos_l := left_positive (by norm_num) (by norm_num) (hc (by norm_num) (by norm_num))
    (hcont (by norm_num) (by norm_num)) hz_l z1 d1 hs.1 pos_m
  rintro x ⟨hx0, hx6⟩
  rcases eq_or_lt_of_le hx0 with h | h
  · subst x; simp [z0]
  · rcases lt_trichotomy x 1 with h1 | h1 | h1
    · have hfx := pos_l x ⟨h, h1⟩
      exact ⟨hfx.le, iff_of_false hfx.ne' (by rintro (e | e | e) <;> linarith)⟩
    · subst x; simp [z1]
    · rcases lt_trichotomy x (7/2) with hr | hr | hr
      · have hfx := pos_m x ⟨h1, hr⟩
        exact ⟨hfx.le, iff_of_false hfx.ne' (by rintro (e | e | e) <;> linarith)⟩
      · subst x; simp [zr]
      · have hfx := pos_r x ⟨hr, hx6⟩
        exact ⟨hfx.le, iff_of_false hfx.ne' (by rintro (e | e | e) <;> linarith)⟩

end Riesz10S3.Tail
