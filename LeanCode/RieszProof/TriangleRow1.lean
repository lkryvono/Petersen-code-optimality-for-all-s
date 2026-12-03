import RieszProof.TriangleFixed
import RieszProof.TriangleCoefficients

namespace Riesz10S3.Triangle
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem bil10 (u v : ℝ) : bilinearNumerator 1 0 u v =
    (((24675607132088936740416000 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 0 v + ((-34510763229031089477388800 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 1 v + ((52240800794875634264601600 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 2 v + ((12510664032841021368921600 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 3 v + ((7161079410733531230881091 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 4 v) +
    (((-34510763229031089477388800 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 0 v + ((56257653381195470233881600 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 1 v + ((-86498217455238200894284800 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 2 v + ((-19626320326672277110771200 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 3 v + ((-9173143331237712662438400 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 4 v) +
    (((52240800794875634264601600 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 0 v + ((-86498217455238200894284800 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 1 v + ((133621166424258495633369600 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 2 v + ((30112079332303620441216000 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 3 v + ((13711664785248365312563200 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 4 v) +
    (((12510664032841021368921600 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 0 v + ((-19626320326672277110771200 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 1 v + ((30112079332303620441216000 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 2 v + ((7030447275354408364032000 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 3 v + ((3409659799975679269824000 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 4 v) +
    (((7161079410733531230881091 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 0 v + ((-9173143331237712662438400 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 1 v + ((13711664785248365312563200 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 2 v + ((3409659799975679269824000 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 3 v + ((2300605992154105884057600 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 4 v) := by
  rw [bilinear_order0]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil11 (u v : ℝ) : bilinearNumerator 1 1 u v =
    (((13265587041215502099523448 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 0 v + ((-4311630253451283971751824 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 1 v + ((23252405754163167941080214 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 2 v + ((21225769429569865781644800 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 3 v + ((-1424786555376380206080000 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 4 v) +
    (((-4311630253451283971751824 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 0 v + ((59126338809533676799197480 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 1 v + ((-75165160529807191145433600 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 2 v + ((-40156953867754767226713600 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 3 v + ((-27811819105231643573414400 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 4 v) +
    (((23252405754163167941080214 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 0 v + ((-75165160529807191145433600 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 1 v + ((193287897860562650667916800 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 2 v + ((151451942353760073265228800 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 3 v + ((17687443605371338593715200 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 4 v) +
    (((21225769429569865781644800 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 0 v + ((-40156953867754767226713600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 1 v + ((151451942353760073265228800 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 2 v + ((130687618891254342861888000 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 3 v + ((668352964295162872051200 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 4 v) +
    (((-1424786555376380206080000 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 0 v + ((-27811819105231643573414400 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 1 v + ((17687443605371338593715200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 2 v + ((668352964295162872051200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 3 v + ((16449906227895679154918400 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 4 v) := by
  rw [bilinear_order1]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil12 (u v : ℝ) : bilinearNumerator 1 2 u v =
    (((13211666992461090047583160 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 0 v + ((-13650256125272235914726400 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 1 v + ((-4611138372377874950054400 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 2 v) +
    (((-13650256125272235914726400 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 0 v + ((16478253885595153767897600 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 1 v + ((13581133973752069038988800 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 2 v) +
    (((-4611138372377874950054400 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 0 v + ((13581133973752069038988800 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 1 v + ((37634166657029708548876800 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 2 v) := by
  rw [bilinear_order2]
  simp only [Fin.sum_univ_three]
  rfl

private theorem bil13 (u v : ℝ) : bilinearNumerator 1 3 u v =
    (((3653806584915124502906880 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 0 v + ((-14215202279005347658483200 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 1 v) +
    (((-14215202279005347658483200 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 0 v + ((57137327024227662290803200 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 1 v) := by
  rw [bilinear_order3]
  simp only [Fin.sum_univ_two]
  rfl

private theorem bil14 (u v : ℝ) : bilinearNumerator 1 4 u v =
    (((110360400315420881203200 : ℤ) : ℝ)*basisEntry 4 0 u*basisEntry 4 0 v) := by
  rw [bilinear_order4]
  simp only [Fin.sum_univ_one]
  rfl

private theorem first : (numerators 1)[0]! = 221189634640508225126400 := by decide +kernel
private theorem second : (numerators 1)[1]! = 220721582020857873177600 := by decide +kernel
private theorem den : denominator 1 = 39069500805538560000000000 := rfl

/-- Exact integer expansion of the cyclic residual for this coefficient row. -/
theorem expansion1 (u v w : ℝ) : polynomial1 u v w = expansionScale 1 * residual 1 u v w := by
  simp only [residual, rootedNumerator, Fin.sum_univ_five, bil10, bil11, bil12, bil13, bil14, first, second, den]
  norm_num (config := {maxSteps := 3000000}) [polynomial1, expansionScale, potential, kernel, basisEntry]
  ring

end Riesz10S3.Triangle
