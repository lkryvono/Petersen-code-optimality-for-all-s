import RieszProof.CellCertFastRect

namespace Riesz10S3.CellCert.FastRect
theorem leaf_rebox {P : List (List ℤ)} {a b : Rect.Box} (h : leaf P a = true)
    (ay : b.yl = a.yl) (by' : b.yh = a.yh) (ax : b.xl = a.xl) (bx : b.xh = a.xh) :
    leaf P b = true := by
  have hab : b = a := by cases a; cases b; simp_all
  rw [hab]
  exact h
end Riesz10S3.CellCert.FastRect