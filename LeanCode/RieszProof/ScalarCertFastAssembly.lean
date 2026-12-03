import RieszProof.CellCertFastRect
namespace Riesz10S3.ScalarBivar
open CellCert
theorem transport_leaf {a b : Rect.Box} {p : List (List ℤ)} (h : FastRect.leaf p a = true)
    (h₁ : a.yl = b.yl) (h₂ : a.yh = b.yh) (h₃ : a.xl = b.xl) (h₄ : a.xh = b.xh) :
    FastRect.leaf p b = true := by
  have e : a = b := by
    cases a
    cases b
    simp_all
  rwa [← e]
end Riesz10S3.ScalarBivar
