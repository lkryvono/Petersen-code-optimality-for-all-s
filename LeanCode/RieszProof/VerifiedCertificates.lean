import RieszProof.LastWindowCertificates
import RieszProof.OrdinaryWindowPhysical
import RieszProof.CellCertAllWindowPrices

/-! Instantiate the analytic theorem using the closed window and row registries. -/
namespace Riesz10S3

theorem verifiedMiddleCertificates : Middle.MiddleCertificates :=
  middleCertificates_of_window_checks Ordinary.window_physical_ok CellCert.WindowPoly.all_window_prices

#print axioms verifiedMiddleCertificates
end Riesz10S3
