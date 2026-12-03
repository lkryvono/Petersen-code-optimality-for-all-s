import CAP.Subdivision.BernSound
import Certificates.CellEP2P2P2P2P2.Cert
import RieszProof.MatchingCertData

/-! The rectangular sign and finite incidence checks for the five matching
edges in Section 8 of the paper. -/

noncomputable section
namespace Riesz10S3.MatchingCert
open CAP.Bernstein
open N10Cert.EP2P2P2P2P2 (lab cert)

/-- The expanded numerator, with integer coefficients divided by their common scale. -/
noncomputable def numerator (z u v : ℝ) : ℝ := pEval params packed z u v / scale

theorem numerator_pos (z u v : ℝ)
    (hz : z ∈ Set.Icc (-86 / 100 : ℝ) (-78 / 100))
    (hu : u ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000))
    (hv : v ∈ Set.Icc (-78 / 100 : ℝ) (485 / 1000)) : 0 < numerator z u v :=
  div_pos ((check_sound params packed tree accepted z u v
    (by norm_num [params] at *; linarith [hz.1])
    (by norm_num [params] at *; linarith [hz.2])
    (by norm_num [params] at *; linarith [hu.1])
    (by norm_num [params] at *; linarith [hu.2])
    (by norm_num [params] at *; linarith [hv.1])
    (by norm_num [params] at *; linarith [hv.2])).2 rfl)
    (by norm_num [scale])

def patternCount (tag : Nat) : Nat :=
  ((List.range 10).flatMap fun i => (List.range 10).flatMap fun j =>
    (List.range 10).filter fun k => i < j && j < k && lab.ptc i j k == tag).length

def edgeCount (tag : Nat) : Nat :=
  ((List.range 10).flatMap fun i => (List.range 10).filter fun j =>
    i < j && lab.tyc i j == tag).length

set_option maxRecDepth 10000 in
theorem pattern_counts : patternCount 0 = 40 ∧ patternCount 1 = 80 := by decide +kernel

theorem edge_counts : edgeCount 0 = 5 ∧ edgeCount 1 = 40 := by decide +kernel

/-- For each distinct labeled edge, count the outsiders forming a marked triangle. -/
theorem marked_incidence : ∀ i j : Fin 10, i ≠ j →
    ((List.range 10).filter fun k =>
      k != i.val && k != j.val && lab.ptc i.val j.val k == 0).length =
      if lab.tyc i.val j.val = 0 then 8 else 2 := by decide +kernel

theorem shares : cert.cnt = [[8, 0], [6, 2]] := rfl

end Riesz10S3.MatchingCert
