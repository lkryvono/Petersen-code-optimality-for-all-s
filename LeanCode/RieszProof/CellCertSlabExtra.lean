import RieszProof.CellCertSlabRects

namespace Riesz10S3.CellCert.SlabRects
open ScalarBivar

def quartic (a b c d : ℚ) : Bi :=
  mul Y (add (C a) (mul Y (add (C b) (mul Y (add (C c) (scale d Y))))))
def s1a := scale (1/10^6) (quartic 7515 13506 10167 (-10290))
def s1e := scale (1/10^6) (quartic (-30829) (-54058) (-38690) 40370)
def s1c := scale (1/10^6) (quartic 1293 1583 1117 (-1227))
def w7 := sub (scale (1/6^7) (pow X 7)) (C (((1/6)^7+2*(7/12)^7)/3))
def c1 := add (scale 2 dot) (C (2/9))
def s1Dq : Bi :=
  add (scale (1/2) (mul s1a (mul (sub (C 41) (scale 6 X)) (sub X (C 3)))))
    (mul dx (add (sub (mul s1e w7) (mul s1c c1)) (scale (0.00466/45) (sub (C 1) s1a))))
def s1 : Bi := sub (add base (mul hminus s1Dq)) (C (126*100/10^8))

end Riesz10S3.CellCert.SlabRects
