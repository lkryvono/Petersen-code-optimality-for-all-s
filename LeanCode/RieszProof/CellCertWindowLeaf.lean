import RieszProof.CellCertFastRect
import RieszProof.CellCertWindowRegistry

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar

/-- The closed descendant rectangle for a root-to-leaf path.
Step 0/1 takes the lower/upper y half, and 2/3 the lower/upper x half. -/
def descendant : Rect.Box → List Nat → Rect.Box
  | b, [] => b
  | b, 0::ds => descendant {b with yh := (b.yl+b.yh)/2} ds
  | b, 1::ds => descendant {b with yl := (b.yl+b.yh)/2} ds
  | b, 2::ds => descendant {b with xh := (b.xl+b.xh)/2} ds
  | b, _::ds => descendant {b with xl := (b.xl+b.xh)/2} ds

noncomputable def leafPass (p : Payload) (path : List Nat) : Bool :=
  FastRect.leaf (mixed Base.den p.den Base.data p.data) (descendant p.box path)

end Riesz10S3.CellCert.WindowPoly

