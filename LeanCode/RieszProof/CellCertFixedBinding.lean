import RieszProof.CellCertBindings
import RieszProof.CellCertFixed

namespace Riesz10S3.CellCert
open S3N10

def edgeInterval (C : Cert) (t : Nat) : Rat × Rat :=
  let iv := C.iv t
  ((iv.1 : Rat)/C.q0, ((iv.1 : Rat) + iv.2)/C.q0)

def column (C : Cert) (w : ColumnWeight) (t : Nat) : List Int :=
  let root := C.blocks[w.rootClass]?.getD []
  let degreeZero := root[0]?.getD []
  let parts := degreeZero[w.column]?.getD []
  parts[t]?.getD []

/-- Chebyshev coefficient after summing the selected degree-zero columns at both roots. -/
def combined (C : Cert) (r : FixedRow) (t j : Nat) : Int :=
  r.columns.foldl (fun s w =>
    let ends := C.tc t
    let count : Int := (if ends.1 = w.rootClass then 1 else 0) +
      (if ends.2 = w.rootClass then 1 else 0)
    s + count * w.weight * ((column C w t)[j]?.getD 0)) 0

def fixedBalance (c : Cell) (r : FixedRow) (prices : List Rat) : Rat :=
  r.a * margin c +
    ((counts c).pairCounts.zip prices).foldl (fun s (n,p) => s + (n : Rat)*p) 0 -
    r.columns.foldl (fun s w => s +
      (((counts c).vertexCounts[w.rootClass]?.getD 0 : Nat) : Rat) *
      ((w.weight : Rat)/10^7)^2/(4*r.a)) 0

end Riesz10S3.CellCert
