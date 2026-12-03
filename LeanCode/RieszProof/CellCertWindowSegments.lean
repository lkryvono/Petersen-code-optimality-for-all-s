import RieszProof.CellCertWindowCompact

namespace Riesz10S3.CellCert.WindowPoly.Compact
open ScalarBivar
noncomputable section

/-- A closed segment of the type interval with the original y-window. -/
def Segment (p : Payload) (l r : ℚ) : Prop :=
  ∀ {y x : ℝ}, (p.box.yl : ℝ) ≤ y → y ≤ p.box.yh → (l : ℝ) ≤ x → x ≤ r →
    0 ≤ intEval (mixed Base.den p.den Base.data p.data) y x

def sliceBox (p : Payload) (l r : ℚ) : Rect.Box := {p.box with xl := l, xh := r}

theorem join {p : Payload} {l c r : ℚ} (left : Segment p l c) (right : Segment p c r) :
    Segment p l r := by
  intro y x hyl hyh hxl hxh
  rcases le_total x (c:ℝ) with hx | hx
  · exact left hyl hyh hxl hx
  · exact right hyl hyh hx hxh

theorem segment_sound (a : CertifiedStrip) (p : Payload) (corr seed : IntPoly) (l r : ℚ)
    (bind : polyLower p.den corr p.data = true) (hs : seed = smallTotal a.toStrip corr)
    (covered : (0:ℚ) ≤ p.box.yl ∧ 0 ≤ l ∧ a.box.yl ≤ p.box.yl ∧ p.box.yh ≤ a.box.yh ∧ a.box.xl ≤ l ∧ r ≤ a.box.xh)
    (tree : Rect.Tree) (passed : FastRect.check seed (sliceBox p l r) tree = true) : Segment p l r := by
  intro y x hy hy' hx hx'
  obtain ⟨yn,xn,yl,yh,xl,xh⟩ := covered
  have h := FastRect.check_sound tree passed hy hy' hx hx'
  rw [hs] at h
  apply recover a p corr bind _ _ _ _ _ _ h
  · exact (show (0:ℝ) ≤ l by exact_mod_cast xn).trans hx
  · exact (show (0:ℝ) ≤ p.box.yl by exact_mod_cast yn).trans hy
  · exact (show (a.box.yl:ℝ) ≤ p.box.yl by exact_mod_cast yl).trans hy
  · exact hy'.trans (by exact_mod_cast yh)
  · exact (show (a.box.xl:ℝ) ≤ l by exact_mod_cast xl).trans hx
  · exact hx'.trans (by exact_mod_cast xh)

end
end Riesz10S3.CellCert.WindowPoly.Compact

