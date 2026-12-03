import RieszProof.TriangleOuter0
import RieszProof.TriangleOuter1
import RieszProof.TriangleOuter2
import RieszProof.TriangleOuter3
import N14.Box.Cell
import Mathlib.Tactic.FinCases

namespace Riesz10S3.Triangle.Outer
open CAP.Bernstein N14.Box
set_option maxRecDepth 100000

private theorem cell_verified (r : Fin 4) (i j k : Fin 2) :
    cellOk (run r) (cell r i j k) = true := by
  fin_cases r
  · exact row0_verified i j k
  · exact row1_verified i j k
  · exact row2_verified i j k
  · exact row3_verified i j k

private noncomputable def side (u : ℝ) : Fin 2 := if u ≤ 0 then 0 else 1

private theorem in_half {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    InIv (ent halves (side u)) u := by
  unfold side; split <;> norm_num [halves, ent, nth, InIv] <;> grind [hu.1, hu.2]

/-- The integer numerator actually passed to the constrained Bernstein checker. -/
noncomputable def target (r : Fin 4) (u v w : ℝ) : ℝ :=
  pEval (boxP (run r) (run r).aH (run r).A 0 0 0) (run r).PpM u v w + 3

/-- The sign proved by the complete thirty-two-octant forest. The three
polynomial premises exclude the Taylor neighborhoods of the contact points. -/
theorem certified (r : Fin 4) (u v w : ℝ)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (hw : w ∈ Set.Icc (-1 : ℝ) 1)
    (huv : u ≤ v) (hvw : v ≤ w) (hG : 0 ≤ gram u v w)
    (hballs : ∀ b ∈ (run r).polys,
      pEval (boxP (run r) (run r).aG (run r).AG 0 0 0) b u v w ≤ 0) :
    0 ≤ target r u v w := by
  have hcuts : ∀ c ∈ (run r).cuts, 0 ≤ cutVal c u v w := by
    simp only [run, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simpa [cutVal, sel, sub_nonneg] using (by first | exact huv | exact hvw)
  have h := cell_sound (run r) (runOk_fit _ (run_verified r))
    (cell r (side u) (side v) (side w)) (cell_verified r _ _ _) u v w
    (in_half hu) (in_half hv) (in_half hw) hG hcuts hballs
  unfold target
  convert h using 1
  change _ = _ + uraw 1 10 (ent halves (side u)).T u +
    uraw 1 10 (ent halves (side v)).T v + uraw 1 10 (ent halves (side w)).T w
  have ht (i : Fin 2) : (ent halves i).T = 1 := by fin_cases i <;> rfl
  have hraw (t : ℝ) : uraw 1 10 1 t = 1 := by
    have hd : ∀ i : Fin 11, CAP.slot 1 1 i = if i.val = 0 then 1 else 0 := by decide +kernel
    unfold uraw
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num [(show CAP.slot 1 1 0 = 1 by decide +kernel)]
    · intro a ha hne
      have hc := hd ⟨a, Finset.mem_range.mp ha⟩
      simpa [hne] using congrArg (fun c : ℕ => (c : ℝ)*t^a) hc
    · simp
  rw [ht, ht, ht, hraw, hraw, hraw]
  change _ = pEval (boxP (run r) (run r).aH (run r).A 0 0 0) (run r).PpM u v w + 1 + 1 + 1
  ring

end Riesz10S3.Triangle.Outer
