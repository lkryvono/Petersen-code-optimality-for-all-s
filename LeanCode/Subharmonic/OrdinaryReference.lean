import Subharmonic.Mean
import Subharmonic.OrdinaryEval

noncomputable section
namespace Subharmonic.Ordinary
open Finset

/-- The mean in the rational table is the actual unordered mean for Q. -/
theorem reference_moment (k : ℕ) :
    zSum Q (fun t => t^k) = 45 * (refMean k : ℝ) := by linarith only [refMean_eq k]

/-- The positive-degree terms of Lᵢ are the parameter controls of the
truncated series. Its constant subtracts the reference and the tail. -/
theorem objective_expand (i : ℕ) (v : ℝ) :
    value (objective i) v =
      (∑ j ∈ range 47, (control i (j+1) : ℝ) * (v^(j+1) - (refMean (j+1) : ℝ))) -
        (tailAllowance : ℝ) := by
  rw [objective, value_cons]
  have hcoeff : value ((List.range 47).map fun j => control i (j+1)) v =
      ∑ j ∈ range 47, (control i (j+1) : ℝ) * v^j := by
    simp only [value, List.length_map, List.length_range]
    exact sum_congr rfl (fun j hj => by simp [List.getElem?_map, List.getElem?_range (mem_range.mp hj)])
  rw [hcoeff, ← List.sum_toFinset _ List.nodup_range]
  change (↑(-(∑ j ∈ range 47, control i (j+1) * refMean (j+1)) - tailAllowance : ℚ) : ℝ) + _ = _
  push_cast
  simp only [pow_succ, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  ring

end Subharmonic.Ordinary
