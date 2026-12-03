import RieszProof.OrdinaryRetained
import RieszProof.MiddleFixedRows

noncomputable section
namespace Riesz10S3.Ordinary
open Finset S3N10 CellCert

/-- The total integer weight assigned to an original root-class/column index. -/
def addressed (ws : List ColumnWeight) (r k : ℕ) : ℤ :=
  (ws.map fun w => if w.rootClass=r ∧ w.column=k then w.weight else 0).sum

def weights (r : FixedRow) (cls k : ℕ) : ℝ := (addressed r.columns cls k : ℝ)/10^7

def sourceCoefficient (c : Cell) (r : FixedRow) (i j : Fin 10) (d : ℕ) : ℤ :=
  if d < 2*c.cert.K+1 then
    ∑ k : colId c.cert c.lab i, addressed r.columns (c.lab.cl i) k *
      nthD 0 (nthD [] (columns c.cert (c.lab.cl i))[k] (c.lab.tyc i j)) d
  else 0

def sourceCost (c : Cell) (r : FixedRow) : ℚ :=
  ∑ i : Fin 10, ∑ k : colId c.cert c.lab i, ((addressed r.columns (c.lab.cl i) k : ℚ)/10^7)^2/(4*r.a)

def columnCost (c : Cell) (r : FixedRow) : ℚ :=
  r.columns.foldl (fun s w => s + (((counts c).vertexCounts[w.rootClass]?.getD 0 : ℕ) : ℚ) *
    ((w.weight : ℚ)/10^7)^2/(4*r.a)) 0

/-- Computational bindings for the actual 45 edges and the original class costs. -/
def PhysicalRowOK (c : Cell) (r : FixedRow) : Prop :=
  sourceCost c r = columnCost c r ∧ ∀ (i j : Fin 10), i < j →
    c.lab.tyc i j = c.lab.tyc j i ∧
      ∀ d : Fin (max 11 (2*c.cert.K+1)), sourceCoefficient c r i j d + sourceCoefficient c r j i d =
        if d.val < 11 then combined c.cert r (c.lab.tyc i j) d else 0

instance (c : Cell) (r : FixedRow) : Decidable (PhysicalRowOK c r) := by
  unfold PhysicalRowOK
  infer_instance

end Riesz10S3.Ordinary