import RieszProof.TriangleFixed
import RieszProof.TriangleCoefficients

namespace Riesz10S3.Triangle
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem bil00 (u v : ℝ) : bilinearNumerator 0 0 u v =
    (((910256321757462824632320 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 0 v + ((-1018923747580358754462720 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 1 v + ((1329413863007405836846080 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 2 v + ((187384923951043401354240 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 3 v + ((43157553961980289819473 : ℤ) : ℝ)*basisEntry 0 0 u*basisEntry 0 4 v) +
    (((-1018923747580358754462720 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 0 v + ((1385558789604435667307520 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 1 v + ((-1812164733974998158981120 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 2 v + ((-253627590006459828633600 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 3 v + ((-49597302445173170795520 : ℤ) : ℝ)*basisEntry 0 1 u*basisEntry 0 4 v) +
    (((1329413863007405836846080 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 0 v + ((-1812164733974998158981120 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 1 v + ((2371829148870496240020480 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 2 v + ((331842312031002920985600 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 3 v + ((64737351677522574167040 : ℤ) : ℝ)*basisEntry 0 2 u*basisEntry 0 4 v) +
    (((187384923951043401354240 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 0 v + ((-253627590006459828633600 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 1 v + ((331842312031002920985600 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 2 v + ((47047507753648888442880 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 3 v + ((9115666160709547837440 : ℤ) : ℝ)*basisEntry 0 3 u*basisEntry 0 4 v) +
    (((43157553961980289819473 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 0 v + ((-49597302445173170795520 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 1 v + ((64737351677522574167040 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 2 v + ((9115666160709547837440 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 3 v + ((2651025628563852072960 : ℤ) : ℝ)*basisEntry 0 4 u*basisEntry 0 4 v) := by
  rw [bilinear_order0]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil01 (u v : ℝ) : bilinearNumerator 0 1 u v =
    (((226045621464205055697064 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 0 v + ((-237965983891462930977592 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 1 v + ((552628692825395892025762 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 2 v + ((224637484598453455441920 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 3 v + ((-123011216303399425612800 : ℤ) : ℝ)*basisEntry 1 0 u*basisEntry 1 4 v) +
    (((-237965983891462930977592 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 0 v + ((1283072652474619220414880 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 1 v + ((-1140822338918913214341120 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 2 v + ((-115252705531719451422720 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 3 v + ((-36186275831425295708160 : ℤ) : ℝ)*basisEntry 1 1 u*basisEntry 1 4 v) +
    (((552628692825395892025762 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 0 v + ((-1140822338918913214341120 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 1 v + ((2498116681418780388556800 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 2 v + ((997072034385437170191360 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 3 v + ((-521296661858904411540480 : ℤ) : ℝ)*basisEntry 1 2 u*basisEntry 1 4 v) +
    (((224637484598453455441920 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 0 v + ((-115252705531719451422720 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 1 v + ((997072034385437170191360 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 2 v + ((550714671323352397532160 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 3 v + ((-330620113860470193392640 : ℤ) : ℝ)*basisEntry 1 3 u*basisEntry 1 4 v) +
    (((-123011216303399425612800 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 0 v + ((-36186275831425295708160 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 1 v + ((-521296661858904411540480 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 2 v + ((-330620113860470193392640 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 3 v + ((208290053838638720148480 : ℤ) : ℝ)*basisEntry 1 4 u*basisEntry 1 4 v) := by
  rw [bilinear_order1]
  simp only [Fin.sum_univ_five]
  rfl

private theorem bil02 (u v : ℝ) : bilinearNumerator 0 2 u v =
    (((282389799467276606302160 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 0 v + ((-198016858833491707591680 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 1 v + ((131797277271694095667200 : ℤ) : ℝ)*basisEntry 2 0 u*basisEntry 2 2 v) +
    (((-198016858833491707591680 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 0 v + ((147187817817779580549120 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 1 v + ((27268599017178862801920 : ℤ) : ℝ)*basisEntry 2 1 u*basisEntry 2 2 v) +
    (((131797277271694095667200 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 0 v + ((27268599017178862801920 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 1 v + ((1992958186631566570536960 : ℤ) : ℝ)*basisEntry 2 2 u*basisEntry 2 2 v) := by
  rw [bilinear_order2]
  simp only [Fin.sum_univ_three]
  rfl

private theorem bil03 (u v : ℝ) : bilinearNumerator 0 3 u v =
    (((69400401372028325709504 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 0 v + ((-290720948019444571023360 : ℤ) : ℝ)*basisEntry 3 0 u*basisEntry 3 1 v) +
    (((-290720948019444571023360 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 0 v + ((1229002931534362114314240 : ℤ) : ℝ)*basisEntry 3 1 u*basisEntry 3 1 v) := by
  rw [bilinear_order3]
  simp only [Fin.sum_univ_two]
  rfl

private theorem bil04 (u v : ℝ) : bilinearNumerator 0 4 u v =
    (((596870345163470515200 : ℤ) : ℝ)*basisEntry 4 0 u*basisEntry 4 0 v) := by
  rw [bilinear_order4]
  simp only [Fin.sum_univ_one]
  rfl

private theorem first : (numerators 0)[0]! = 1968060987244329062400 := by decide +kernel
private theorem second : (numerators 0)[1]! = 1193777899375327257600 := by decide +kernel
private theorem den : denominator 0 = 744180967724544000000000 := rfl

/-- Exact integer expansion of the cyclic residual for this coefficient row. -/
theorem expansion0 (u v w : ℝ) : polynomial0 u v w = expansionScale 0 * residual 0 u v w := by
  simp only [residual, rootedNumerator, Fin.sum_univ_five, bil00, bil01, bil02, bil03, bil04, first, second, den]
  norm_num (config := {maxSteps := 3000000}) [polynomial0, expansionScale, potential, kernel, basisEntry]
  ring

end Riesz10S3.Triangle
