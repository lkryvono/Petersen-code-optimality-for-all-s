import CAP.UniPos.PolySound
import CAP.Transport.Hex
import Mathlib.Tactic.NormNum

/-! Strict interval bounds for rational power polynomials. Each packed CAP
certificate is bound to the application polynomial by checking every signed
coefficient, the positive common denominator, and both ends of the cover. -/

namespace Subharmonic.Bernstein
open Finset CAP.UniPos

/-- Ascending power coefficients, evaluated on a real argument. -/
noncomputable def eval (p : List ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ range p.length, (((p[j]?).getD 0 : ℚ) : ℝ) * x ^ j

structure Cert where
  degree : ℕ
  width : ℕ
  workWidth : ℕ
  exponent : ℕ
  scale : ℕ
  packed : ℕ
  cuts : List ℕ

def Cert.params (c : Cert) : PParams :=
  ⟨c.degree, c.width, c.width, c.workWidth, c.exponent, 0, 1⟩

def Cert.matches (c : Cert) (p : List ℚ) (j : ℕ) : Prop :=
  (coefZG c.params c.packed j : ℚ) = c.scale * (p[j]?).getD 0

instance (c : Cert) (p : List ℚ) (j : ℕ) : Decidable (c.matches p j) :=
  inferInstanceAs (Decidable ((_ : ℚ) = _))

noncomputable def Cert.check (c : Cert) (p : List ℚ) : Bool :=
  decide (p.length = c.degree + 1 ∧ 0 < c.scale ∧
    3 * 2 ^ c.exponent ≤ 4 * lastCut 0 c.cuts) &&
  (List.range p.length).all (fun j => decide (c.matches p j)) &&
  checkPoly c.params c.packed 0 c.cuts

theorem Cert.sound (c : Cert) {p : List ℚ} (hc : c.check p = true) {x : ℝ}
    (ha : 0 ≤ x) (hb : x ≤ 3/4) : 0 < eval p x := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨hlen, hs, hlast⟩, hcoeff⟩, hcap⟩ := hc
  have hright : (3/4 : ℝ) ≤ (lastCut 0 c.cuts : ℝ) / 2 ^ c.exponent :=
    (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by exact_mod_cast hlast.trans_eq (Nat.mul_comm ..))
  have hsign := (checkPoly_sound c.params c.packed 0 c.cuts hcap x
    (by simpa [Cert.params] using ha) (by simpa [Cert.params] using hb.trans hright)).2 rfl
  have heval : pEvalG c.params c.packed x = c.scale * eval p x := by
    simp only [pEvalG, eval, Cert.params, ← hlen, mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    have he : (coefZG c.params c.packed j : ℝ) = (c.scale : ℝ) * ((p[j]?).getD 0 : ℚ) :=
      by exact_mod_cast (hcoeff j (mem_range.mp hj) : (_ : ℚ) = _)
    exact (congrArg (· * x^j) he).trans (mul_assoc ..)
  exact pos_of_mul_pos_right (heval ▸ hsign) (Nat.cast_nonneg c.scale)

end Subharmonic.Bernstein
