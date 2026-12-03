import RieszProof.ScalarCertBivarSound

namespace Riesz10S3.ScalarBivar
def denom := mul (sub (C 6) X) (sub (C 41) (scale 6 X))
def contact := mul (pow (sub X (C 1)) 2) (pow (sub X (C (7/2))) 2)
def dot := sub (scale (1/3) X) (C 1)
def dotSq := pow dot 2
def internal := scale (1/2000) (pow (sub (add (scale 4 dotSq) (scale 2 dot)) (C 1)) 2)
def cross := scale (1/100) dotSq
def hplus := add hminus (C (126/100000000))
def elliptic := sub (scale (1/62500) (pow X 6)) (C 0.0106)
def thetaLow := sub (scale (5/4) Y) (scale 0.3 (pow Y 2))
def thetaSlope := scale (7/5) Y
def pCore := add (Rlo 36) (scale (0.0096/81) (mul hminus denom))
def qCore (a : ℚ) (q : Bi) :=
  add (mul contact (Rlo 36)) (mul denom (sub (mul hminus (sub q (scale a Y)))
    (scale (max a 0 * 126 / 100000000) Y)))
def lowNum := scale 0.0059 Y
def lowDen := add (C 1) (scale 4.5 Y)
def ordinary (n b : Bi) := add (mul (mul b contact) (Rlo 36)) (mul (mul n hminus) (mul denom dotSq))
def ordinaryHigh (n b : Bi) := add (add (mul (mul b contact) (Rlo 36))
  (scale 0.00045 (mul (mul b hminus) denom))) (mul (mul n hplus) (mul denom (sub dotSq (C 7.964))))
def lowerMoment := add (Rlo 36) (scale (0.0213/27) (mul (mul Y hminus) (sub (C 41) (scale 6 X))))
def band (a : Bi) := sub (Rlo 36) (mul denom (mul a (add (scale (1/81) (mul hminus elliptic))
  (C (0.19*126/(81*100000000))))))
end Riesz10S3.ScalarBivar
