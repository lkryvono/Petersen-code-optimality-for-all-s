import RieszProof.TriangleResidual
import Mathlib.Algebra.DualNumber

namespace Riesz10S3.Triangle

/-- Zero-based indices of the 35 printed free coordinates in Appendix E.2. -/
def freeIndex : Fin 35 → ℕ :=
  ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41]

/-- The integer printed in each column, with denominator 10^8. -/
def freeEntry : Fin 4 → Fin 35 → ℤ :=
  ![![264460, 160415, 122316528, -136918813, 178641207, 25180021, 186185733, -243511298, -34081440, -6664683, 318716717, 44591615, 8699141, 6322052, 1224926, 356234, 30185868, -16529745, -153299048, -15487188, -4862564, 335686720, 133982469, -70049717, 74002789, -44427381, 27989167, -26608697, 17710380, 19778498, 3664243, 267805584, -39065894, 165148396, 80205],
    ![566144, 564946, 63158235, -88331723, 133712486, 32021561, 143993786, -221395758, -50234377, -23479039, 342008891, 77073110, 35095572, 17994720, 8727165, 5888496, 54328233, -3646800, -192388331, -102783381, -71185499, 494728353, 387647498, 45271742, 334500355, 1710677, 42104214, -34938394, -11802399, 42176771, 34761473, 96326203, -36384397, 146245347, 282472],
    ![698362, 698141, 59781106, -77624596, 135206199, 38898298, 117771135, -209346389, -51301403, -27410946, 374834617, 89505708, 44668483, 25823380, 18546026, 20851190, 54221657, 2440789, -215046552, -146079362, -101179208, 585825237, 493880394, 141874442, 437906707, 90414717, 76221939, -39044268, -28344271, 55293633, 44668009, 49531307, -30202181, 123823937, 349068],
    ![203170, 203169, 5064922, -3669590, 26467131, 8449839, 5181320, -23230003, -3623272, -570625, 146904014, 40998979, 25701907, 17396399, 14312282, 13309878, 6822026, -553037, -24955868, -20580089, -15274501, 177720766, 195483390, 94838692, 220063373, 101955966, 56144156, -4487834, 1507136, 6163996, -2035921, 785303, -5291992, 21524595, 101585]]

/-- The full rows in `MatrixChecks` agree exactly with the displayed free data. -/
theorem free_coordinates : ∀ (r : Fin 4) (i : Fin 35),
    (numerators r)[freeIndex i]! * 10^8 = freeEntry r i * (denominator r : ℤ) := by
  decide +kernel

def contactCoordinate (p a : Fin 3) : ℚ :=
  if a.val < 2-p.val then -2/3 else 1/6

/-- Set coordinate `a` to its contact value plus ε precisely in the chosen direction. -/
def contactJet (p d a : Fin 3) : DualNumber ℚ :=
  (contactCoordinate p a, if a = d then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
/-- The ε coefficient of (P1) is its formal partial derivative in direction `d`.
All 36 first partials at the three contact points vanish exactly. -/
theorem contact_derivative_zero : ∀ (r : Fin 4) (p d : Fin 3),
    (residual r (contactJet p d 0) (contactJet p d 1) (contactJet p d 2)).snd = 0 := by
  decide +kernel

end Riesz10S3.Triangle
