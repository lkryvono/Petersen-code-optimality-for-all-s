import Subharmonic.CWMatrix

/-! For large Gram matrices, bind each packed row once. Polynomial arithmetic
can then read an entry from a small integer instead of the full packed Gram. -/
namespace Subharmonic.CWMatrix
open CAP CAP.PSD

def rowWord (chunks : Array ℕ) (i : ℕ) : ℕ := chunks[i]?.getD 0

def rowsMatch (P : Params) (data : ℕ) (chunks : Array ℕ) : Bool :=
  (List.finRange P.n).all fun i =>
    rowWord chunks i == triRow P.w P.n data i

def fromRow (P : Params) (chunks : Array ℕ) (i j : ℕ) : ℤ :=
  (slot P.w (rowWord chunks i) (j-i) : ℤ) - 2^(P.a-1)

def chunkGram (P : Params) (chunks : Array ℕ) : Matrix (Fin P.n) (Fin P.n) ℤ :=
  fun i j => if i = j then 2*fromRow P chunks i i
    else if i < j then fromRow P chunks i j else fromRow P chunks j i

def chunkMatrix (P : Params) (d : ℕ) (chunks : Array ℕ) : Matrix (Fin P.n) (Fin P.n) ℚ :=
  fun i j => (chunkGram P chunks i j : ℚ) / d

theorem chunk_psd (P : Params) (d data cols : ℕ) (chunks : Array ℕ)
    (hd : 0 < d) (hm : rowsMatch P data chunks = true) (ht : check P data cols = true) :
    ((chunkMatrix P d chunks).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  have row (i : Fin P.n) : rowWord chunks i = triRow P.w P.n data i :=
    beq_iff_eq.mp (List.all_eq_true.mp hm i (by simp))
  have entry (i j : Fin P.n) (hij : i ≤ j) : fromRow P chunks i j = dataEntry P data i j := by
    rw [fromRow, row, triRow_eq, slot_packSum, dataEntry]
    · intro s _
      exact triEnt_lt ..
    · have hi := i.isLt
      have hj := j.isLt
      change i.val ≤ j.val at hij
      omega
  have he (i j : Fin P.n) : chunkGram P chunks i j = gram P data i j := by
    unfold chunkGram gram
    split_ifs with h h'
    · rw [entry _ _ le_rfl]
    · exact entry i j h'.le
    · exact entry j i (le_of_not_gt h')
  have scaled : (chunkMatrix P d chunks).map (Rat.cast : ℚ → ℝ) =
      (d : ℝ)⁻¹ • (gram P data).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [chunkMatrix, he, div_eq_mul_inv, mul_comm]
  exact scaled.symm ▸ (check_sound P data cols ht).posSemidef.smul
    (inv_nonneg.mpr (Nat.cast_pos.mpr hd : (0:ℝ) < d).le)

end Subharmonic.CWMatrix
