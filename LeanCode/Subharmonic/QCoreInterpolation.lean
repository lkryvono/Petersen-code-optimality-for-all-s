import Mathlib.Tactic

/-! Pairwise interpolation at the three contacts of two orthogonal pentagons.
All variables in this file are in the normalized coordinate `z = (1+t)/2`. -/

namespace Subharmonic.QCore

structure Model where
  eta : ℝ
  h₁ : ℝ
  h₂ : ℝ
  h₃ : ℝ
  h₆ : ℝ

noncomputable def outer : Model := ⟨61/20, 1363/1600, 481/800, 1451/1200, 62/25⟩
noncomputable def innerModel : Model := ⟨13/4, 629/800, 781/1200, 617/600, 20/9⟩

def contact (y : ℝ) : Prop := (y - 1/2) * (y^2 - 3*y/4 + 1/16) = 0

noncomputable def w (z : ℝ) : ℝ := 1 / (4*(1-z))
noncomputable def h (m : Model) (z : ℝ) : ℝ :=
  m.h₁*z + m.h₂*z^2 + m.h₃*z^3 + m.h₆*z^6

noncomputable def g (m : Model) (z : ℝ) : ℝ := (55/8 - m.eta) * w z - (w z)^2 - h m z

noncomputable def slopeNum (m : Model) (y : ℝ) : ℝ :=
  2*(55/8 - m.eta)*(1-y) - 1 - 8*(1-y)^3*(m.h₁+2*m.h₂*y+3*m.h₃*y^2+6*m.h₆*y^5)

noncomputable def hRem (m : Model) (z y : ℝ) : ℝ :=
  m.h₂ + m.h₃*(2*y+z) + m.h₆*(5*y^4+4*z*y^3+3*z^2*y^2+2*z^3*y+z^4)

noncomputable def denom (z y : ℝ) : ℝ := 16*(1-z)^2*(1-y)^3

/-- The polynomial whose sign is checked on each of the six boxes. -/
noncomputable def cleared (m : Model) (z y L : ℝ) : ℝ :=
  4*(55/8-m.eta)*(1-z)*(1-y) - 3 + y + 2*z +
    denom z y * (m.eta*L - hRem m z y)

noncomputable def penaltyRate (cross : Bool) (z y : ℝ) : ℝ :=
  if cross then 1/25 else (256/2000)*(z-3/4+y)^2

noncomputable def outerRate (cross : Bool) (z y : ℝ) : ℝ :=
  penaltyRate cross z y - 8*(3/25000000)*29^2

theorem interpolation (m : Model) {z y L : ℝ} (hz : z < 1) (hy : y < 1)
    (hc : slopeNum m y = 0) :
    (g m z - g m y + (z-y)^2*m.eta*L) * denom z y = (z-y)^2 * cleared m z y L := by
  have he : (g m z - g m y + (z-y)^2*m.eta*L) * denom z y =
      (z-y)^2 * cleared m z y L + 2*(1-z)^2*(z-y)*slopeNum m y := by
    unfold g w h cleared denom hRem slopeNum
    field_simp [ne_of_gt (sub_pos.mpr hz), ne_of_gt (sub_pos.mpr hy)] <;> ring
  simpa only [hc, mul_zero, add_zero] using he

end Subharmonic.QCore
