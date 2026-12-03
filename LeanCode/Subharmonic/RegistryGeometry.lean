import Subharmonic.Cover
import RieszProof.CellCertCover

/-! Threshold comparisons for the harmonic cover. The 79 unmodified margins
are exact rational sums of the labelled triple constants. The S2 margin
includes the contribution of the eight marked triples. -/
namespace Subharmonic
open S3N10 Riesz10S3.CellCert

/-- Each capped ordinary cell pays the harmonic excess required by the
ordinary scalar comparison. The strengthened S2 estimate is used once. -/
theorem ordinaryMargin_of_s2
    (s2 : ∀ X : Cloud, UnitCloud X → Capped X →
      InCell (denominatorFor .S2) (intervalsFor .S2) X → 9/20000 < H X)
    {X : Cloud} (hx : UnitCloud X) (hc : Capped X) (ho : OrdinaryCell X) :
    9/20000 < H X := by
  obtain ⟨c, hn, hi⟩ : ∃ c ∈ noncore, InCell (denominatorFor c) (intervalsFor c) X :=
    ho.elim slab_registered (fun h => let ⟨c, h₁, h₂⟩ := ordinary_registered h;
      ⟨c, nonslab_subset_noncore h₁, h₂⟩)
  by_cases hs : c = .S2
  · exact s2 X hx hc (hs ▸ hi)
  · have small : ∀ c ∈ noncore, c ≠ .S2 → (9/20000 : ℚ) < margin c := by decide +kernel
    have hr := (Rat.cast_lt (K := ℝ)).mpr (small c hn hs)
    push_cast at hr
    exact hr.trans_le (margin_of_inCell c hn X hx hi)

end Subharmonic
