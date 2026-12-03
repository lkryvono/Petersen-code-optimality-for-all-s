import RieszProof.AnalyticMiddle
import RieszProof.OrdinaryFixedChecks
import RieszProof.CellCertS1Price

/-! The fixed-row registry and the last S1 scalar comparison, used by the final instance. -/
namespace Riesz10S3

theorem middleCertificates_of_window_checks
    (rows : Middle.CertifiedPhysicalWindows) (prices : Middle.CertifiedWindowPrices) :
    Middle.MiddleCertificates where
  fixedRows := Ordinary.fixed_physical_ok
  windowRows := rows
  windowPrices := prices
  s1Price := by
    intro y hy hu x hl hx
    have h := Slabs.s1_scalar (by linarith only [hy] : 0.005 ≤ y) hu hl hx
    unfold Slabs.S1.q
    linarith only [h]

#print axioms middleCertificates_of_window_checks
end Riesz10S3
