import CAP.PSD.Sound
import CAP.Transport.Hex

/-! Bind a rational coefficient matrix to the integer Gram matrix checked by
`CAP.PSD`. The row-major entries are also used by the polynomial identity check. -/
namespace Subharmonic.CWMatrix

def intMatrix (n : ℕ) (entries : Array ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => entries[i.val * n + j.val]?.getD 0

def ratMatrix (n d : ℕ) (entries : Array ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (intMatrix n entries i j : ℚ) / d

def entriesMatch (P : CAP.PSD.Params) (rows : ℕ) (entries : Array ℤ) : Bool :=
  (List.finRange P.n).all fun i => (List.finRange P.n).all fun j =>
    decide (intMatrix P.n entries i j = CAP.PSD.gram P rows i j)

/-- `bind` relates every matrix coefficient used by the polynomial verifier
to the packed integer data. The positive denominator preserves its sign. -/
theorem psd_of_check (P : CAP.PSD.Params) (d rows cols : ℕ) (entries : Array ℤ)
    (hd : 0 < d)
    (hbind : entriesMatch P rows entries = true)
    (hcheck : CAP.PSD.check P rows cols = true) :
    ((ratMatrix P.n d entries).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  have bind (i j : Fin P.n) : intMatrix P.n entries i j = CAP.PSD.gram P rows i j :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hbind i (by simp)) j (by simp))
  have scaled : (ratMatrix P.n d entries).map (Rat.cast : ℚ → ℝ) =
      (d : ℝ)⁻¹ • (CAP.PSD.gram P rows).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [ratMatrix, bind, div_eq_mul_inv, mul_comm]
  exact scaled.symm ▸ (CAP.PSD.check_sound P rows cols hcheck).posSemidef.smul
    (inv_nonneg.mpr (Nat.cast_pos.mpr hd : (0:ℝ) < d).le)

end Subharmonic.CWMatrix
