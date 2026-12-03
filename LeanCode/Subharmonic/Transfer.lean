import Subharmonic.ResolventCert
import Mathlib.Tactic

/-! Rational transfer on the three pentagon contacts (Section 2).
All sums are over an arbitrary finite type so the same argument covers
the 45 edges under any labeling. -/
set_option maxHeartbeats 1000000
namespace Subharmonic.Resolvent
noncomputable section
open scoped BigOperators

def psi (a z : ℝ) := z / (1-a*z)
def D (z : ℝ) := (z-1/2)^2 * (z^2-3*z/4+1/16)^2
def C (a : ℝ) := (1-a/2)^2*(1-3*a/4+a^2/16)^2
def w (z : ℝ) := 1/(4*(1-z))
def theta (a : ℝ) := a^3*(1-a)
def gamma (a : ℝ) := 25*(61*a-40)/(256*21*(1-a))
def rem (a z : ℝ) := D z / (21*(1-z))*(24+16*z-21*a/(1-a*z))

def b₁ (x : ℝ) := x^3-3*x^2/2+15*x/16-1/7
def b₂ (x : ℝ) := x^2-3*x/2+61/84
def b₃ (x : ℝ) := x-25/42
def L (x z : ℝ) := b₁ x*z+b₂ x*z^2+b₃ x*z^3+16/21*z^6

def sextic (c₁ c₂ c₃ c₄ c₅ c₆ z : ℝ) :=
  c₁*z+c₂*z^2+c₃*z^3+c₄*z^4+c₅*z^5+c₆*z^6

variable {ι : Type*} [Fintype ι]
def gap (f : ℝ → ℝ) (x q : ι → ℝ) : ℝ := ∑ i, (f (x i)-f (q i))

private theorem denominator {a z : ℝ} (ha : a < 1) (hz0 : 0 ≤ z) (hz : z ≤ 1) :
    0 < 1-a*z := by
  by_cases ha0 : 0 ≤ a
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hz)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) hz0]

private theorem c_pos {a : ℝ} (ha : a < 1) : 0 < C a :=
  mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by nlinarith [sq_nonneg a]))

/-- Cleared contact interpolation identity M2, with the degree-six adjustment. -/
theorem small_identity {a μ z : ℝ} (h : 1-a*z ≠ 0) :
    C a*psi a z =
      (μ*a^4-a^5)/1024 +
      sextic (low1 a μ) (a*low2 a μ) (a^2*low3 a μ) (a^3*low4 a μ)
        (a^4*low5 a μ) (μ*a^4) z + a^4*D z*(a/(1-a*z)-μ) := by
  unfold C psi sextic low1 low2 low3 low4 low5 D
  field_simp [h] <;> ring

/-- Pointwise identity M3, centered at zero to remove its constant coefficient. -/
theorem m3_identity {a z : ℝ} (ha : a ≠ 0) (h1 : 1-a ≠ 0) (hz : 1-z ≠ 0)
    (haz : 1-a*z ≠ 0) :
    C a / theta a * psi a z =
      gamma a * (w z-1/4) + L (1/a) z + rem a z - rem a 0 := by
  unfold C theta psi gamma w L b₁ b₂ b₃ rem D
  field_simp [ha,h1,hz,haz] <;> ring

/-- The rational endpoint identity used in the harmonic credit, without taking a limit. -/
theorem endpoint_identity {z : ℝ} (hz : 1-z ≠ 0) :
    L 1 z + rem 1 z - rem 1 0 =
      25/64 * (73/21*(w z-1/4)-(w z^2-1/16)) := by
  unfold L b₁ b₂ b₃ rem D w
  field_simp [hz] <;> ring

private theorem rem_decreasing {a b z : ℝ} (hab : a ≤ b) (hz : z < 1)
    (ha : 0 < 1-a*z) (hb : 0 < 1-b*z) : rem b z ≤ rem a z := by
  unfold rem
  exact mul_le_mul_of_nonneg_left (by
    have : a/(1-a*z) ≤ b/(1-b*z) := (div_le_div_iff₀ ha hb).2 (by nlinarith)
    linarith [show 21*a/(1-a*z) = 21*(a/(1-a*z)) by ring,
              show 21*b/(1-b*z) = 21*(b/(1-b*z)) by ring])
    (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))

private theorem rem_mid {a z : ℝ} (ha : a ≤ 3/4) (hz0 : 0 ≤ z) (hz : z ≤ 3/4) :
    0 ≤ rem a z := by
  have hz1 : z < 1 := by linarith
  have h := denominator (a := (3/4 : ℝ)) (by norm_num) hz0 hz1.le
  have eqn : rem (3/4) z = D z/ (21*(1-z)*(1-3/4*z)) * ((3/4-z)*(12*z+11)) := by
    unfold rem
    field_simp [h.ne',sub_ne_zero.mpr hz1.ne'] <;> ring_nf <;> field_simp [show 4-z*3≠0 by linarith] <;> ring
  apply le_trans _ (rem_decreasing ha hz1 (denominator (by linarith) hz0 hz1.le) h)
  rw [eqn]
  have hd : 0 ≤ D z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hzpos := sub_pos.mpr hz1
  positivity

def k (a : ℝ) := min 1 (gamma a / credit)

private theorem credit_pos : 0 < credit := by norm_num [credit]

private theorem k_le_one (a : ℝ) : k a ≤ 1 := min_le_left _ _

private theorem k_pos {a : ℝ} (ha : 3/4 ≤ a) (h1 : a < 1) : 0 < k a :=
  lt_min (by norm_num) (div_pos (div_pos (by linarith) (by linarith)) credit_pos)

private theorem rem_high {a z : ℝ} (ha : 3/4 ≤ a) (ha1 : a < 1)
    (hz0 : 0 ≤ z) (hz : z ≤ 3/4) : k a * rem 1 z ≤ rem a z := by
  have hz1 : z < 1 := by linarith
  have haz := denominator ha1 hz0 hz1.le
  have h1z : 0 < 1-z := sub_pos.mpr hz1
  have hr := rem_decreasing ha1.le hz1 haz (by simpa using h1z)
  by_cases hpos : 0 ≤ rem 1 z
  · exact (mul_le_of_le_one_left hpos (k_le_one a)).trans hr
  by_cases hk : 1 ≤ gamma a / credit
  · simpa [k,min_eq_left hk] using hr
  have hzquarter : 1/4 ≤ z := by
    by_contra! hsmall
    have hsign : 0 ≤ (1/4-z)*(16*z+12) := mul_nonneg (by linarith) (by positivity)
    have hfrac : 0 ≤ D z/(21*(1-z)^2) := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    apply hpos
    calc
      0 ≤ D z/(21*(1-z)^2)*((1/4-z)*(16*z+12)) := mul_nonneg hfrac hsign
      _ = rem 1 z := by
        unfold rem
        simp only [one_mul]
        field_simp [h1z.ne'] <;> ring
  have hden : 0 < 441*credit*(1-a)*(1-z)^2*(1-a*z) := by
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) credit_pos) (sub_pos.mpr ha1))
      (sq_pos_of_pos h1z)) haz
  have hid : rem a z - (gamma a / credit) * rem 1 z =
      D z * m4 a z / (441*credit*(1-a)*(1-z)^2*(1-a*z)) := by
    unfold rem gamma m4
    simp only [one_mul]
    field_simp [credit_pos.ne',h1z.ne',haz.ne',(sub_pos.mpr ha1).ne'] <;> ring_nf <;>
      field_simp [show 1-z*a ≠ 0 by nlinarith] <;> ring
  rw [show k a = gamma a / credit from min_eq_right (le_of_not_ge hk), ← sub_nonneg, hid]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (m4_nonneg ha ha1.le hzquarter hz)) hden.le

/-- Six moment comparisons, including centering and tightness in degrees one and two. -/
def Moments (x q : ι → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 6 → 0 ≤ gap (fun z => z^j) x q

private theorem six_nonneg {x q : ι → ℝ} (hm : Moments x q)
    {u v b d e f : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ gap (sextic u v b d e f) x q := by
  have h j (h₁ : 1 ≤ j) (h₂ : j ≤ 6) := hm j h₁ h₂
  have hsum := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg hu (h 1 (by decide) (by decide)))
      (mul_nonneg hv (h 2 (by decide) (by decide))))
      (mul_nonneg hb (h 3 (by decide) (by decide))))
      (mul_nonneg hd (h 4 (by decide) (by decide))))
      (mul_nonneg he (h 5 (by decide) (by decide))))
      (mul_nonneg hf (h 6 (by decide) (by decide)))
  simp only [gap,sextic,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,pow_one] at hsum ⊢
  linarith only [hsum]

/-- Applying the polynomial comparison after summing a pointwise lower bound. -/
private theorem sum_lower {x q : ι → ℝ} {P : ℝ → ℝ} {a S b u : ℝ}
    (hd : ∀ i, P (x i) - P (q i) + b*(w (x i) - w (q i)) +
        u*(55/8*(w (x i) - w (q i)) - (w (x i)^2 - w (q i)^2)) ≤
      S*(psi a (x i) - psi a (q i))) :
    gap P x q + b*gap w x q + u*(55/8*gap w x q - gap (fun z => w z^2) x q) ≤
      S * gap (psi a) x q := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  simp only [gap,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h ⊢
  linarith only [h]

theorem small_gap {x q : ι → ℝ} (hm : Moments x q)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hc : ∀ i, D (q i) = 0) {a : ℝ} (ha : 0 < a) (hi : a ≤ 40/61) :
    0 ≤ gap (psi a) x q := by
  have ha1 : a < 1 := by linarith
  obtain ⟨μ,hμ,hmua,h₁,h₂,h₃,h₄,h₅⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ a ∧
      0 ≤ low1 a μ ∧ 0 ≤ low2 a μ ∧ 0 ≤ low3 a μ ∧ 0 ≤ low4 a μ ∧ 0 ≤ low5 a μ := by
    by_cases hs : a ≤ 2/5
    · exact ⟨0,le_rfl,ha.le,low1_0 ha.le hs,low2_0 ha.le hs,low3_0 ha.le hs,
        low4_0 ha.le hs,low5_0 ha.le hs⟩
    · have lo : 2/5 ≤ a := le_of_not_ge hs
      exact ⟨2/5,by norm_num,lo,low1_1 lo hi,low2_1 lo hi,low3_1 lo hi,low4_1 lo hi,low5_1 lo hi⟩
  let P := sextic (low1 a μ) (a*low2 a μ) (a^2*low3 a μ) (a^3*low4 a μ)
        (a^4*low5 a μ) (μ*a^4)
  have hp : 0 ≤ gap P x q := six_nonneg hm h₁ (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  have hpair (i : ι) : P (x i) - P (q i) ≤ C a*(psi a (x i) - psi a (q i)) := by
    have hxden := denominator ha1 (hx i).1 (hx i).2
    have hxr : μ ≤ a/(1-a*x i) := (le_div_iff₀ hxden).2 (by
      nlinarith [mul_nonneg hμ (mul_nonneg ha.le (hx i).1)])
    have hpr := mul_nonneg (mul_nonneg (pow_nonneg ha.le 4)
      (show 0 ≤ D (x i) from mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sub_nonneg.mpr hxr)
    have hqid := small_identity (μ := μ) (denominator ha1 (hq i).1 (hq i).2).ne'
    rw [hc i] at hqid
    dsimp only [P]
    linarith only [small_identity (μ := μ) hxden.ne',hqid,hpr]
  have h := sum_lower (b := 0) (u := 0) (fun i => by simpa using hpair i)
  exact nonneg_of_mul_nonneg_right (hp.trans (by simpa using h)) (c_pos ha1)

private theorem large_lower {x q : ι → ℝ} (hm : Moments x q)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 3/4) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 3/4)
    (hc : ∀ i, D (q i) = 0) (hh : 0 ≤ gap w x q)
    {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : ρ ≤ 1) (hγ : ρ*credit ≤ gamma a)
    (hrem : ∀ i, ρ * rem 1 (x i) ≤ rem a (x i)) :
    ρ*(25/64)*(55/8*gap w x q - gap (fun z => w z^2) x q) ≤
      C a / theta a * gap (psi a) x q := by
  let X := 1/a
  have hX : 1 ≤ X := (le_div_iff₀ ha).2 (by linarith)
  let P := sextic (b₁ X-ρ*b₁ 1) (b₂ X-ρ*b₂ 1) (b₃ X-ρ*b₃ 1) 0 0 ((1-ρ)*16/21)
  have hpos : 0 ≤ X-1 := sub_nonneg.mpr hX
  have hρ : 0 ≤ 1-ρ := sub_nonneg.mpr hr
  have b1pos : 0 ≤ b₁ X-ρ*b₁ 1 := by
    calc
      0 ≤ (X-1)^3 + 3/2*(X-1)^2 + 15/16*(X-1) + (1-ρ)*(33/112) := by positivity
      _ = _ := by unfold b₁; ring
  have b2pos : 0 ≤ b₂ X-ρ*b₂ 1 := by
    calc
      0 ≤ (X-1)^2 + (X-1)/2 + (1-ρ)*(19/84) := by positivity
      _ = _ := by unfold b₂; ring
  have b3pos : 0 ≤ b₃ X-ρ*b₃ 1 := by
    calc
      0 ≤ X-1 + (1-ρ)*(17/42) := by positivity
      _ = _ := by unfold b₃; ring
  have hp : 0 ≤ gap P x q := six_nonneg hm b1pos b2pos b3pos le_rfl le_rfl (by positivity)
  have hpair (i : ι) :
      P (x i)-P (q i)+(gamma a-ρ*credit)*(w (x i)-w (q i))+
        (ρ*(25/64))*(55/8*(w (x i)-w (q i))-(w (x i)^2-w (q i)^2)) ≤
      C a / theta a * (psi a (x i)-psi a (q i)) := by
    have zx : x i < 1 := lt_of_le_of_lt (hx i).2 (by norm_num)
    have zq : q i < 1 := lt_of_le_of_lt (hq i).2 (by norm_num)
    have mx := m3_identity ha.ne' (sub_pos.mpr ha1).ne' (sub_pos.mpr zx).ne'
      (denominator ha1 (hx i).1 zx.le).ne'
    have mq := m3_identity ha.ne' (sub_pos.mpr ha1).ne' (sub_pos.mpr zq).ne'
      (denominator ha1 (hq i).1 zq.le).ne'
    have ex := endpoint_identity (sub_pos.mpr zx).ne'
    have eq := endpoint_identity (sub_pos.mpr zq).ne'
    have hcq (b : ℝ) : rem b (q i) = 0 := by simp [rem,hc i]
    rw [hcq] at mq eq
    dsimp only [P,sextic,X,credit]
    unfold L at mx mq ex eq
    nlinarith only [mx,mq,hrem i,show ρ*(_ - _) = 0 from
      congrArg (fun y : ℝ => ρ*y) (sub_eq_zero.mpr ex) |>.trans (mul_zero _),
      show ρ*(_ - _) = 0 from congrArg (fun y : ℝ => ρ*y) (sub_eq_zero.mpr eq) |>.trans (mul_zero _)]
  have hbound := sum_lower hpair
  linarith only [hp,mul_nonneg (sub_nonneg.mpr hγ) hh,hbound]

theorem capped_gap {x q : ι → ℝ} (hm : Moments x q)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 3/4) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 3/4)
    (hc : ∀ i, D (q i) = 0) (hh : 0 ≤ gap w x q)
    (hgate : gap (fun z => w z^2) x q ≤ 55/8*gap w x q) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 ≤ gap (psi a) x q := by
  by_cases hlo : a ≤ 40/61
  · exact small_gap hm (fun i => ⟨(hx i).1,(hx i).2.trans (by norm_num)⟩)
      (fun i => ⟨(hq i).1,(hq i).2.trans (by norm_num)⟩) hc ha hlo
  have hs : 0 < C a / theta a := div_pos (c_pos ha1) (mul_pos (pow_pos ha _) (sub_pos.mpr ha1))
  by_cases hmid : a ≤ 3/4
  · have hγ : 0*credit ≤ gamma a := by
      unfold gamma
      rw [zero_mul]
      exact div_nonneg (by linarith) (by linarith)
    have hl := large_lower hm hx hq hc hh ha ha1 (ρ := 0) (by norm_num) hγ
      (fun i => by simpa using rem_mid hmid (hx i).1 (hx i).2)
    exact nonneg_of_mul_nonneg_right (by simpa using hl) hs
  · have lo : 3/4 ≤ a := le_of_not_ge hmid
    have hγ := (le_div_iff₀ credit_pos).1 (min_le_right 1 (gamma a/credit))
    have hl := large_lower hm hx hq hc hh ha ha1 (k_le_one a) hγ
      (fun i => rem_high lo ha1 (hx i).1 (hx i).2)
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (mul_nonneg (k_pos lo ha1).le (by norm_num))
      (sub_nonneg.mpr hgate)).trans hl) hs

/-- A strict fixed gate gives a strict resolvent gap on the last parameter interval. -/
theorem capped_gap_strict {x q : ι → ℝ} (hm : Moments x q)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 3/4) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 3/4)
    (hc : ∀ i, D (q i) = 0) (hh : 0 ≤ gap w x q)
    (hgate : gap (fun z => w z^2) x q < 55/8*gap w x q) {a : ℝ} (ha : 3/4 ≤ a) (ha1 : a < 1) :
    0 < gap (psi a) x q := by
  have ha0 : 0 < a := by linarith
  have hγ := (le_div_iff₀ credit_pos).1 (min_le_right 1 (gamma a/credit))
  have hl := large_lower hm hx hq hc hh ha0 ha1 (k_le_one a) hγ
    (fun i => rem_high ha ha1 (hx i).1 (hx i).2)
  exact pos_of_mul_pos_right ((mul_pos (mul_pos (k_pos ha ha1) (by norm_num))
    (sub_pos.mpr hgate)).trans_le hl) (div_pos (c_pos ha1) (mul_pos (pow_pos ha0 _) (sub_pos.mpr ha1))).le

end
end Subharmonic.Resolvent
