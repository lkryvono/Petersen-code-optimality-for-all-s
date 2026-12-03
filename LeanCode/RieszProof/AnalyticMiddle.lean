import RieszProof.LowerRange
import RieszProof.MiddleLowerPayments
import RieszProof.UpperCellCover
import RieszProof.MiddleUpperPayments
import RieszProof.SlabAssembly
import RieszProof.SlabCapFacts

/-! Blueprint A16 with only exact certificate interfaces remaining as parameters. -/
namespace Riesz10S3
namespace Middle
open CellCert

/-- The surviving certificate inputs. The first two bind the actual integer row data,
the third concerns the registered C9 polynomials, and the last is the C10 scalar
inequality for S1. Other certificate interfaces are discharged by the imported proofs. -/
structure MiddleCertificates : Prop where
  fixedRows : FixedRowBindings
  windowRows : CertifiedPhysicalWindows
  windowPrices : CertifiedWindowPrices
  s1Price : ∀ y : ℝ, 0.18 ≤ y → y ≤ 1.7 → ∀ x : ℝ, 0.15 ≤ x → x ≤ 4.71 →
    0 < ScalarBivar.normalized y x + Riesz10S3.Slabs.S1.q y x

theorem classify_from_certificates (C : MiddleCertificates) (p : ℝ)
    (hl : 201/200 ≤ p) (hu : p ≤ 27/10) : PetersenAt p := by
  apply classify_from_cells (fun _ => ScalarBivar.corePrices) _ _ _ p hl hu
  · intro y lo hi X hm hn cell
    exact hn (lower_from_physical_registry C.fixedRows
      (C.windowPrices _ _ ep5First_registered.1) lo hi hm.1 hm.2 cell)
  · intro y lo hi X hm hn cell floor
    have h17 : y ≤ 1.7 := by linarith only [hi]
    have hw := hm.2 P harmonic_endpoint.1
    have cap := ordinary_dot_cap (by linarith : 0.005 ≤ y) h17 hm.1 hn hw cell floor
    apply upper_ordinary_exclusion C.windowPrices lo h17 hm.1 hn hw cell floor
    intro c hc hwin hin w hw'
    exact Ordinary.window_payment hwin hw' (C.windowRows c hwin w hw') hm.1
      (nonslab_ordered_slack hc hm.1 hin (fun i j h => (cap i j h).le))
  · intro y lo hi X hm hn cell _
    have h17 : y ≤ 1.7 := by linarith only [hi]
    exact Riesz10S3.Slabs.slab_middle_from_certificates lo h17 hm.1 (hm.2 P harmonic_endpoint.1) hn cell
      (Riesz10S3.Slabs.capRectangles_verified (by linarith) h17) (C.s1Price y lo h17)
      (fun w hw => C.windowPrices .S2 w hw)

#print axioms classify_from_certificates
end Middle
end Riesz10S3
