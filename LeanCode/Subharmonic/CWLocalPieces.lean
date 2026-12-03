import Subharmonic.CWLocal
import Subharmonic.CWFast

/-! Verify a large Gram polynomial a few rows at a time. Each row uses a
matrix-vector product before multiplying by its outer feature. -/
namespace Subharmonic.CWLocalPieces
open CWPolynomial CWThreePoint CWLocal Finset Matrix

def rawMul (p q : Poly) : Poly := p.flatMap fun e => mulTerm e q

@[simp] theorem eval_rawMul (p q : Poly) (u v w : ℝ) :
    eval (rawMul p q) u v w = eval p u v w * eval q u v w := by
  induction p <;> simp_all [rawMul, eval, eval_mulTerm, add_mul]

def linearRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : List Poly) (i : Fin n) :=
  sumFin fun j : Fin n => scale (A i j) (b.getD j.val [])

def rawRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : List Poly) (i : Fin n) :=
  rawMul (b.getD i.val []) (linearRow A b i)

theorem eval_flatMap {α : Type} (rows : List α) (F : α → Poly) (u v t : ℝ) :
    eval (rows.flatMap F) u v t = (rows.map fun i => eval (F i) u v t).sum := by
  induction rows <;> simp_all [eval]

structure Piece {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : List Poly) where
  rows : List (Fin n)
  data : Poly
  checked : CWFast.equal (rows.flatMap (rawRow A b)) data = true

private theorem pieces_eval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {b : List Poly}
    (cs : List (Piece A b)) (u v t : ℝ) :
    eval (cs.flatMap Piece.data) u v t = eval ((cs.flatMap Piece.rows).flatMap (rawRow A b)) u v t := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.flatMap_append, CWFast.eval_append, ih,
      CWFast.equal_sound c.checked u v t]

theorem block_sound {n : ℕ} (w : Weight) (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosSemidef) (b : List Poly) (cs : List (Piece A b))
    (cover : cs.flatMap Piece.rows = List.finRange n) (total : Poly)
    (ok : CWFast.equal (rawMul (weightPoly w) (cs.flatMap Piece.data)) total = true)
    {u v t : ℝ} (h : Physical u v t) : 0 ≤ eval total u v t := by
  rw [← CWFast.equal_sound ok, eval_rawMul, pieces_eval, cover, eval_weight, eval_flatMap,
    List.finRange, List.map_ofFn, Fin.sum_ofFn]
  apply mul_nonneg (w.nonneg h)
  simpa only [Function.comp_apply, rawRow, eval_rawMul, linearRow, eval_sumFin, eval_scale,
    dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, star_trivial] using
    hA.dotProduct_mulVec_nonneg (fun i => eval (b.getD i.val []) u v t)

/-- Literal transport for a sparse block. The low fifteen bits of each slot
give three exponents. The remaining bits give a biased integer coefficient. -/
def unpack (d bits : ℕ) : ℕ → ℕ → Poly
  | 0, _ => []
  | n+1, x =>
    let c : ℤ := ((x >>> 15) % 2^bits : ℕ) - (2^(bits-1) : ℤ)
    (x%32, (x>>>5)%32, (x>>>10)%32, (c:ℚ)/d) ::
      unpack d bits n (x >>> (bits+15))

end Subharmonic.CWLocalPieces
