import RieszProof.TriangleFixed
import RieszProof.TriangleCoefficients

namespace Riesz10S3.Triangle
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem bil20 (u v : ℝ) : bilinearNumerator 2 0 u v =
    (((66174750572266828800 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 0 v + ((-85926618329426380800 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 1 v + ((149666627021742835200 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 2 v + ((43058506944245990400 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 3 v + ((31901957730173143647 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 4 v) +
    (((-85926618329426380800 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 0 v + ((130366866802995648000 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 1 v + ((-231736178907090547200 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 2 v + ((-56788135494387494400 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 3 v + ((-30342572024342860800 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 4 v) +
    (((149666627021742835200 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 0 v + ((-231736178907090547200 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 1 v + ((414923525935203801600 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 2 v + ((99078426245478758400 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 3 v + ((49445818566263078400 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 4 v) +
    (((43058506944245990400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 0 v + ((-56788135494387494400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 1 v + ((99078426245478758400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 2 v + ((28585214372461824000 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 3 v + ((20529540632064844800 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 4 v) +
    (((31901957730173143647 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 0 v + ((-30342572024342860800 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 1 v + ((49445818566263078400 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 2 v + ((20529540632064844800 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 3 v + ((23081244053680512000 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 4 v) := by
  rw [bilinear_order0]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil21 (u v : ℝ) : bilinearNumerator 2 1 u v =
    (((29245642369565302616 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 0 v + ((-14309851642121469248 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 1 v + ((63545146298435901038 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 2 v + ((60020713360338393600 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 3 v + ((2701833640791667200 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 4 v) +
    (((-14309851642121469248 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 0 v + ((153926534867701835640 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 1 v + ((-238045979611451289600 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 2 v + ((-161702684860093977600 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 3 v + ((-112000417866131558400 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 4 v) +
    (((63545146298435901038 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 0 v + ((-238045979611451289600 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 1 v + ((648479787868329177600 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 2 v + ((546701358878888371200 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 3 v + ((157048044777383961600 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 4 v) +
    (((60020713360338393600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 0 v + ((-161702684860093977600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 1 v + ((546701358878888371200 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 2 v + ((484741234289772633600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 3 v + ((100084654598680281600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 4 v) +
    (((2701833640791667200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 0 v + ((-112000417866131558400 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 1 v + ((157048044777383961600 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 2 v + ((100084654598680281600 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 3 v + ((84373945866099187200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 4 v) := by
  rw [bilinear_order1]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil22 (u v : ℝ) : bilinearNumerator 2 2 u v =
    (((32091945401594871880 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 0 v + ((-43220088570739046400 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 1 v + ((-31375716996231820800 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 2 v) +
    (((-43220088570739046400 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 0 v + ((61207338184901798400 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 1 v + ((49445293871524723200 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 2 v) +
    (((-31375716996231820800 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 0 v + ((49445293871524723200 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 1 v + ((54828726090202713600 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 2 v) := by
  rw [bilinear_order2]
  simp only [Fin.sum_univ_three]
  rfl

private theorem bil23 (u v : ℝ) : bilinearNumerator 2 3 u v =
    (((8564011174845763200 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 0 v + ((-33432332188926988800 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 1 v) +
    (((-33432332188926988800 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 0 v + ((137067021574526937600 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 1 v) := by
  rw [bilinear_order3]
  simp only [Fin.sum_univ_two]
  rfl

private theorem bil24 (u v : ℝ) : bilinearNumerator 2 4 u v =
    (((386401145418086400 : ℤ) : ℝ)*basisEntry 4 0 u*basisEntry 4 0 v) := by
  rw [bilinear_order4]
  simp only [Fin.sum_univ_one]
  rfl

private theorem scale_value : expansionScale 2 = 2461378550748929280000000000 := rfl

private theorem first : (numerators 2)[0]! = 773052461745177600 := by decide +kernel
private theorem second : (numerators 2)[1]! = 772807825590796800 := by decide +kernel
private theorem den : denominator 2 = 110695092480000000000 := rfl

/-- Exact integer expansion of the cyclic residual for this coefficient row. -/
theorem expansion2 (u v w : ℝ) : polynomial2 u v w = expansionScale 2 * residual 2 u v w := by
  simp only [residual, rootedNumerator, Fin.sum_univ_five, bil20, bil21, bil22, bil23, bil24, first, second, den, scale_value]
  norm_num (config := {maxSteps := 3000000}) [polynomial2, expansionScale, potential, kernel, basisEntry]
  ring

end Riesz10S3.Triangle
