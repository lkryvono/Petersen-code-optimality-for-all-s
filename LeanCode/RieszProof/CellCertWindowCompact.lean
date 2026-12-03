import RieszProof.CellCertFastRect
import RieszProof.CellCertWindowRegistry

namespace Riesz10S3.CellCert.WindowPoly.Compact
open ScalarBivar MatchingCert
noncomputable section

def scale : ℕ := 2^160

/-- Coefficient inequalities over nonnegative inputs. Missing coefficients are zero. -/
def rowLower (d : ℕ) : List ℤ → List ℤ → Bool
  | [], bs => bs.all (fun z => decide (0 ≤ z))
  | as, [] => as.all (fun z => decide ((d:ℤ)*z ≤ 0))
  | a::as,b::bs => decide ((d:ℤ)*a ≤ (scale:ℤ)*b) && rowLower d as bs

def polyLower (d : ℕ) : IntPoly → IntPoly → Bool
  | [], bs => bs.all (rowLower d [])
  | as, [] => as.all (fun a => rowLower d a [])
  | a::as,b::bs => rowLower d a b && polyLower d as bs

private theorem row_lower (d : ℕ) (x : ℝ) (hx : 0 ≤ x) (a b : List ℤ) (h : rowLower d a b = true) :
    (d:ℝ)*horner x (fun i : ℤ => (i:ℝ)) a ≤ (scale:ℝ)*horner x (fun i : ℤ => (i:ℝ)) b := by
  induction a generalizing b with
  | nil =>
    simp only [horner, mul_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    induction b with
    | nil => simp [horner]
    | cons z zs ih =>
      have hh : (0 ≤ z) ∧ zs.all (fun z : ℤ => decide (0 ≤ z)) = true := by simpa [rowLower] using h
      exact add_nonneg (by change 0 ≤ (z:ℝ); exact_mod_cast hh.1) (mul_nonneg hx (ih hh.2))
  | cons z zs ih =>
    cases b with
    | nil =>
      have hh : ((d:ℤ)*z≤0) ∧ zs.all (fun i : ℤ => decide ((d:ℤ)*i≤0)) = true := by simpa [rowLower] using h
      have hzs : rowLower d zs [] = true := by cases zs <;> simpa [rowLower] using hh.2
      have e := ih [] hzs
      simp only [horner, mul_zero] at e ⊢
      have ee : (d:ℝ)*z ≤ 0 := by exact_mod_cast hh.1
      nlinarith only [ee, mul_nonpos_of_nonneg_of_nonpos hx e]
    | cons w ws =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      have hh : (d:ℝ)*z ≤ (scale:ℝ)*w := by exact_mod_cast of_decide_eq_true head
      have e := mul_le_mul_of_nonneg_left (ih ws tail) hx
      simp only [horner]
      linarith

private theorem poly_lower (d : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (a b : IntPoly)
    (h : polyLower d a b = true) : (d:ℝ)*intEval a y x ≤ (scale:ℝ)*intEval b y x := by
  induction a generalizing b with
  | nil =>
    simp only [intEval, horner, mul_zero]
    induction b with
    | nil => simp [horner]
    | cons w ws ih =>
      have hh : rowLower d [] w = true ∧ polyLower d [] ws = true := by simpa [polyLower] using h
      have e := row_lower d x hx [] w hh.1
      simp only [horner, mul_zero] at e
      have ee := mul_nonneg hy (ih hh.2)
      simp only [horner]
      nlinarith only [e, ee]
  | cons z zs ih =>
    cases b with
    | nil =>
      have hh : rowLower d z [] = true ∧ zs.all (fun a => rowLower d a []) = true := by simpa only [polyLower,List.all_cons,Bool.and_eq_true] using h
      have hzs : polyLower d zs [] = true := by cases zs <;> simpa [polyLower] using hh.2
      have e := row_lower d x hx z [] hh.1
      have ee := ih [] hzs
      simp only [intEval, horner, mul_zero] at ee e ⊢
      nlinarith only [e, mul_nonpos_of_nonneg_of_nonpos hy ee]
    | cons w ws =>
      obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
      have e := row_lower d x hx z w hh
      have ee := mul_le_mul_of_nonneg_left (ih ws ht) hy
      unfold intEval at ee ⊢
      simp only [horner]
      linarith

structure Strip where
  lower : IntPoly
  box : Rect.Box

structure CertifiedStrip extends Strip where
  lower_bound : ∀ {y x : ℝ}, box.yl ≤ y → y ≤ box.yh → box.xl ≤ x → x ≤ box.xh →
    (Base.den : ℝ)*intEval lower y x ≤ (scale:ℝ)*intEval Base.data y x

private theorem scaled_value (k : ℤ) (a : IntPoly) (y x : ℝ) :
    intEval (scaled k a) y x = k * intEval a y x := by
  unfold intEval scaled
  have hr (r : List ℤ) : horner x (fun i : ℤ => (i:ℝ)) (r.map (k*·)) = k*horner x (fun i : ℤ => (i:ℝ)) r := by
    induction r with
    | nil => simp [horner]
    | cons z zs ih => simp [horner, ih]; ring
  induction a with
  | nil => simp [horner]
  | cons v vs ih => simp [horner, hr, ih]; ring

def baseDifference (a : Strip) := mixed Base.den scale Base.data (scaled (-1) a.lower)

theorem lower_bound_of_check (a : Strip) {y x : ℝ} (h : 0 ≤ intEval (baseDifference a) y x) :
    (Base.den : ℝ)*intEval a.lower y x ≤ (scale:ℝ)*intEval Base.data y x := by
  unfold baseDifference at h
  rw [mixed_eval, scaled_value] at h
  norm_num at h; linarith

def smallTotal (a : Strip) (corr : IntPoly) := mixed 1 1 a.lower corr

theorem recover (a : CertifiedStrip) (p : Payload) (corr : IntPoly)
    (bind : polyLower p.den corr p.data = true) {y x : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hyl : a.box.yl ≤ y) (hyh : y ≤ a.box.yh) (hxl : a.box.xl ≤ x) (hxh : x ≤ a.box.xh)
    (h : 0 ≤ intEval (smallTotal a.toStrip corr) y x) :
    0 ≤ intEval (mixed Base.den p.den Base.data p.data) y x := by
  have h1 := a.lower_bound hyl hyh hxl hxh
  have h2 := poly_lower p.den x y hx hy corr p.data bind
  have h3 := mul_nonneg (mul_nonneg (Nat.cast_nonneg Base.den) (Nat.cast_nonneg p.den)) h
  simp only [smallTotal, mixed_eval, Nat.cast_one, one_mul] at h3
  have result : 0 ≤ (scale:ℝ)*intEval (mixed Base.den p.den Base.data p.data) y x := by
    rw [mixed_eval]
    nlinarith only [h3, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p.den),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Base.den)]
  exact nonneg_of_mul_nonneg_right result (by norm_num [scale])

end
end Riesz10S3.CellCert.WindowPoly.Compact

