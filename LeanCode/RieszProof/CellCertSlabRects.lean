import RieszProof.CellCertRect

namespace Riesz10S3.CellCert.SlabRects

open ScalarBivar

def contactSquare : Bi := pow (mul (sub X (C 1)) (sub X (C (7/2)))) 2
def dx : Bi := mul (sub (C 6) X) (sub (C 41) (scale 6 X))
def dot : Bi := sub (scale (1/3) X) (C 1)
def base : Bi := mul contactSquare (Rlo 36)
def hUpper : Bi := add hminus (C (126/100000000))
def s2HighSmall : Bi := sub base (scale 0.033 (mul Y (mul hUpper dx)))
def s2HighLarge : Bi := sub base (scale 0.0122 (mul hUpper dx))
def s0 : Bi := add base (scale 0.00152 (mul hminus (mul dx (pow dot 2))))
def s2AllSmall : Bi := add base (scale 0.004 (mul Y (mul hminus (mul dx (pow dot 2)))))

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tiny : ℚ := 1/1000000000000

theorem s2_high_small_check : Rect.leaf (sub s2HighSmall (C tiny))
    ⟨0.14,0.30,4.455,4.71⟩ = true := by decide +kernel

end Riesz10S3.CellCert.SlabRects
