import RieszProof.TriangleFixed
import RieszProof.TriangleCoefficients

namespace Riesz10S3.Triangle
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem bil30 (u v : ℝ) : bilinearNumerator 3 0 u v =
    (((235478043861474355200 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 0 v + ((-170606353853746944000 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 1 v + ((1230508235764615449600 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 2 v + ((392849398009366502400 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 3 v + ((275482839299226067503 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 4 v) +
    (((-170606353853746944000 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 0 v + ((240889612558758912000 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 1 v + ((-1080007878766184524800 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 2 v + ((-168452940230481715200 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 3 v + ((-26529462601488000000 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 4 v) +
    (((1230508235764615449600 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 0 v + ((-1080007878766184524800 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 1 v + ((6829852434473550182400 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 2 v + ((1906122024236042726400 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 3 v + ((1194931488356490931200 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 4 v) +
    (((392849398009366502400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 0 v + ((-168452940230481715200 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 1 v + ((1906122024236042726400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 2 v + ((808792318372071398400 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 3 v + ((665405739427732531200 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 4 v) +
    (((275482839299226067503 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 0 v + ((-26529462601488000000 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 1 v + ((1194931488356490931200 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 2 v + ((665405739427732531200 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 3 v + ((618802033965157324800 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 4 v) := by
  rw [bilinear_order0]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil31 (u v : ℝ) : bilinearNumerator 3 1 u v =
    (((129077839290441661784 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 0 v + ((-42815617648944405032 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 1 v + ((258510767005128895262 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 2 v + ((317169215567805081600 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 3 v + ((-25711762381141939200 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 4 v) +
    (((-42815617648944405032 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 0 v + ((650669415305725369920 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 1 v + ((-1160246688795042508800 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 2 v + ((-956808239142684902400 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 3 v + ((-710141166327958041600 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 4 v) +
    (((258510767005128895262 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 0 v + ((-1160246688795042508800 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 1 v + ((8262582983754304665600 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 2 v + ((9088401812428641024000 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 3 v + ((4409234668281339187200 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 4 v) +
    (((317169215567805081600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 0 v + ((-956808239142684902400 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 1 v + ((9088401812428641024000 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 2 v + ((10231172878792208716800 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 3 v + ((4740130535808248985600 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 4 v) +
    (((-25711762381141939200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 0 v + ((-710141166327958041600 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 1 v + ((4409234668281339187200 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 2 v + ((4740130535808248985600 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 3 v + ((2610250667065249689600 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 4 v) := by
  rw [bilinear_order1]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil32 (u v : ℝ) : bilinearNumerator 3 2 u v =
    (((159179273734678554640 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 0 v + ((-208648103859253094400 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 1 v + ((70069674737973657600 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 2 v) +
    (((-208648103859253094400 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 0 v + ((286576125051867033600 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 1 v + ((-94653914618329113600 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 2 v) +
    (((70069674737973657600 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 0 v + ((-94653914618329113600 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 1 v + ((36510259048125004800 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 2 v) := by
  rw [bilinear_order2]
  simp only [Fin.sum_univ_three]
  rfl

private theorem bil33 (u v : ℝ) : bilinearNumerator 3 3 u v =
    (((65499335763624567360 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 0 v + ((-246034968414236467200 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 1 v) +
    (((-246034968414236467200 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 0 v + ((1000720154330209152000 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 1 v) := by
  rw [bilinear_order3]
  simp only [Fin.sum_univ_two]
  rfl

private theorem bil34 (u v : ℝ) : bilinearNumerator 3 4 u v =
    (((4722883607223936000 : ℤ) : ℝ)*basisEntry 4 0 u*basisEntry 4 0 v) := by
  rw [bilinear_order4]
  simp only [Fin.sum_univ_one]
  rfl

private theorem scale_value : expansionScale 3 = 103377899131455029760000000000 := rfl

private theorem first : (numerators 3)[0]! = 9445767214447872000 := by decide +kernel
private theorem second : (numerators 3)[1]! = 9445720722509030400 := by decide +kernel
private theorem den : denominator 3 = 4649193884160000000000 := rfl

/-- Exact integer expansion of the cyclic residual for this coefficient row. -/
theorem expansion3 (u v w : ℝ) : polynomial3 u v w = expansionScale 3 * residual 3 u v w := by
  simp only [residual, rootedNumerator, Fin.sum_univ_five, bil30, bil31, bil32, bil33, bil34, first, second, den, scale_value]
  norm_num (config := {maxSteps := 3000000}) [polynomial3, expansionScale, potential, kernel, basisEntry]
  ring

end Riesz10S3.Triangle
