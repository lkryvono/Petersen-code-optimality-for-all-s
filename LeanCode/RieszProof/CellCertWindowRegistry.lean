import RieszProof.CellWindows.Base

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar

/-- Strict lower bound for an individual window, edge type, and endpoint choice. -/
def Price (c : Cell) (w : Window) (tau : ℕ) (upper : Bool) : Prop :=
  ∀ {y x : ℝ}, (w.lo : ℝ) ≤ y → y ≤ (w.hi : ℝ) →
    ((3*(1+(edgeInterval c.cert tau).1) : ℚ) : ℝ) ≤ x →
    x ≤ ((3*(1+min (edgeInterval c.cert tau).2 (97/200)) : ℚ) : ℝ) →
    0 < eval (total c w tau upper) y x

/-- Payloads can be shared by different certificate rows. Their correspondence
to the original named row is checked separately at every occurrence. -/
structure Payload where
  den : ℕ
  data : IntPoly
  box : Rect.Box

structure VerifiedPayload extends Payload where
  scale_pos : 0 < den
  nonneg : ∀ {y x : ℝ}, box.yl ≤ y → y ≤ box.yh → box.xl ≤ x → x ≤ box.xh →
    0 ≤ intEval (mixed Base.den den Base.data data) y x

noncomputable def binds (p : Payload) (c : Cell) (w : Window) (tau : ℕ) (u : Bool) : Bool :=
  intBind p.den p.data (correction c w tau u) &&
  decide (p.box.yl = w.lo ∧ p.box.yh = w.hi ∧
    p.box.xl = 3*(1+(edgeInterval c.cert tau).1) ∧
    p.box.xh = 3*(1+min (edgeInterval c.cert tau).2 (97/200)))

theorem price_of_binding (p : VerifiedPayload) (c : Cell) (w : Window) (tau : ℕ) (u : Bool)
    (h : binds p.toPayload c w tau u = true) : Price c w tau u := by
  obtain ⟨hb,hbounds⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hyl,hyh,hxl,hxh⟩ := of_decide_eq_true hbounds
  intro y x hy hy' hx hx'
  apply positive_of_check Base.positive_scale p.scale_pos Base.binding hb
  exact p.nonneg (hyl.symm ▸ hy) (hyh.symm ▸ hy') (hxl.symm ▸ hx) (hxh.symm ▸ hx')

structure VerifiedWindow (c : Cell) where
  window : Window
  positive : ∀ (tau : Fin c.cert.nt) (upper : Bool), Price c window tau upper

end Riesz10S3.CellCert.WindowPoly
