import RieszProof.TriangleResidual

namespace Riesz10S3.Triangle

theorem bilinear_order0 (r : Fin 4) (u v : ℝ) :
    bilinearNumerator r 0 u v = ∑ i : Fin 5, ∑ j : Fin 5,
      (integerBlock r 0 i j : ℝ) * basisEntry 0 i u * basisEntry 0 j v := rfl

theorem bilinear_order1 (r : Fin 4) (u v : ℝ) :
    bilinearNumerator r 1 u v = ∑ i : Fin 5, ∑ j : Fin 5,
      (integerBlock r 1 i j : ℝ) * basisEntry 1 i u * basisEntry 1 j v := rfl

theorem bilinear_order2 (r : Fin 4) (u v : ℝ) :
    bilinearNumerator r 2 u v = ∑ i : Fin 3, ∑ j : Fin 3,
      (integerBlock r 2 i j : ℝ) * basisEntry 2 i u * basisEntry 2 j v := rfl

theorem bilinear_order3 (r : Fin 4) (u v : ℝ) :
    bilinearNumerator r 3 u v = ∑ i : Fin 2, ∑ j : Fin 2,
      (integerBlock r 3 i j : ℝ) * basisEntry 3 i u * basisEntry 3 j v := rfl

theorem bilinear_order4 (r : Fin 4) (u v : ℝ) :
    bilinearNumerator r 4 u v = ∑ i : Fin 1, ∑ j : Fin 1,
      (integerBlock r 4 i j : ℝ) * basisEntry 4 i u * basisEntry 4 j v := rfl

end Riesz10S3.Triangle
