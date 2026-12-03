import RieszProof.CellCertFixedBinding

/-! Lightweight kernel presentation of the finite source-incidence
and rational cost predicate. The public bridge is definitional equality. -/
noncomputable section
namespace Riesz10S3.Ordinary.PhysicalKernel
open Finset S3N10 CellCert

abbrev Column := List (List ℤ)
def columns (C : Cert) (r : ℕ) : List Column := nthD [] (nthD [] C.blocks r) 0
abbrev colId (C : Cert) (L : Lab) (i : Fin 10) := Fin (columns C (L.cl i)).length

def ofWindow (w : Window) : FixedRow := ⟨w.fraction, 0, 0, 0, 0, 0, 0, 0, 0, w.columns⟩

/-- The total integer weight assigned to an original root-class/column index. -/
def addressed (ws : List ColumnWeight) (r k : ℕ) : ℤ :=
  (ws.map fun w => if w.rootClass=r ∧ w.column=k then w.weight else 0).sum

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
def RowOK (c : Cell) (r : FixedRow) : Prop :=
  sourceCost c r = columnCost c r ∧ ∀ (i j : Fin 10), i < j →
    c.lab.tyc i j = c.lab.tyc j i ∧
      ∀ d : Fin (max 11 (2*c.cert.K+1)), sourceCoefficient c r i j d + sourceCoefficient c r j i d =
        if d.val < 11 then combined c.cert r (c.lab.tyc i j) d else 0

instance (c : Cell) (r : FixedRow) : Decidable (RowOK c r) := by
  unfold RowOK
  infer_instance

end Riesz10S3.Ordinary.PhysicalKernel
