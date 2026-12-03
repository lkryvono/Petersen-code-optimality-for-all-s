import RieszProof.MiddleLowerPayments
import RieszProof.OrdinaryFixedChecks

/-! The physical lower-band cases of Theorem 1. -/
namespace Riesz10S3.Middle
open S3N10 CellCert CellCert.WindowPoly

/-- For exponents 2 < s ≤ 2.2 the global minimizer is Petersen, independently
of the C9 bivariate signs. Here p=s/2. -/
theorem minimizer_through_110 {p : ℝ} (hp : 1 < p) (hu : p ≤ 1.1)
    {X : Cloud} (hm : Minimizes (2*p) X) : Congruent X P :=
  first_tenth_all_cells Ordinary.fixed_physical_ok hp hu hm

/-- A13 needs precisely the first EP5P2 window's numerical certificate.
All remaining fixed and window payments have been discharged. -/
theorem lower_noncore_from_ep5
    (hprice : ∀ (t : Fin Cell.EP5P2.cert.nt) (u : Bool), Price .EP5P2 ep5First t u) :
    LowerExclusion := by
  intro y lo hi X hm hn hcell
  exact hn (lower_from_physical_registry Ordinary.fixed_physical_ok hprice lo hi hm.1 hm.2 hcell)

/-- The lower noncore branch in terms of the complete C9 registry. -/
theorem lower_noncore_from_C9 (C9 : CertifiedWindowPrices) : LowerExclusion :=
  lower_noncore_from_ep5 (C9 .EP5P2 ep5First ep5First_registered.1)

#print axioms minimizer_through_110
#print axioms lower_noncore_from_C9
end Riesz10S3.Middle