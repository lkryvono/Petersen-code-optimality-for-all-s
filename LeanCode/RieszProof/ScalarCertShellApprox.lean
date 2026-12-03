import RieszProof.ScalarCertCover
import RieszProof.ScalarCertTaylor

namespace Riesz10S3.ScalarShell
open Riesz10S3.ScalarCover

noncomputable section

def approx (L z : ℝ) := ∑ i ∈ Finset.range 7, (L*z)^i / (i.factorial : ℝ)
def radius (s : Form) : ℝ := 0.00000002 *
  (|(s.c : ℝ)| + |(s.e : ℝ)| + 0.3 * (|(s.d : ℝ)| + |(s.f : ℝ)|))

theorem approx_error {b L z : ℝ} (hb : 0 < b) (hz : |z| ≤ 0.3)
    (hL : |L| ≤ 0.7) (hlog : |Real.log b - L| ≤ 0.00000001) :
    |b ^ z - approx L z| ≤ 0.00000002 := by
  have hx : |L*z| ≤ 0.21 := by
    rw [abs_mul]
    exact (mul_le_mul hL hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have herr : |Real.log b*z-L*z| ≤ 0.000000003 := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul hlog hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he := CAP.Interval.abs_exp_neg_sub_le (a := -(Real.log b*z)) (b := -(L*z))
    (by linarith [(abs_le.mp herr).2, (abs_le.mp hx).2])
    (by linarith [(abs_le.mp hx).2])
  rw [neg_neg, neg_neg, neg_sub_neg, abs_sub_comm (L*z) (Real.log b*z)] at he
  have ht := Real.exp_bound (x := L*z) (n := 7) (by linarith) (by decide)
  have hp := pow_le_pow_left₀ (abs_nonneg _) hx 7
  have tri := abs_sub_le (Real.exp (Real.log b*z)) (Real.exp (L*z)) (approx L z)
  rw [Real.rpow_def_of_pos hb]
  change |Real.exp (L*z) - approx L z| ≤ _ at ht
  norm_num [Nat.factorial] at ht hp
  linarith

theorem form_error (s : Form) {z u v u₀ v₀ : ℝ} (hz : |z| ≤ 0.3)
    (hu : |u-u₀| ≤ 0.00000002) (hv : |v-v₀| ≤ 0.00000002) :
    |s.val z u v - s.val z u₀ v₀| ≤ radius s := by
  have bound (c d : ℝ) : |c + d*z| ≤ |c| + |d| * 0.3 :=
    (abs_add_le _ _).trans (add_le_add (le_refl _) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
  calc
    _ = |((s.c : ℝ) + s.d*z)*(u-u₀) + ((s.e : ℝ) + s.f*z)*(v-v₀)| := by congr 1; unfold Form.val; ring
    _ ≤ |(s.c : ℝ)+s.d*z| * |u-u₀| + |(s.e : ℝ)+s.f*z| * |v-v₀| := by
      simpa only [abs_mul] using abs_add_le (((s.c : ℝ) + s.d*z)*(u-u₀)) (((s.e : ℝ) + s.f*z)*(v-v₀))
    _ ≤ (|(s.c : ℝ)| + |(s.d : ℝ)| * 0.3)*0.00000002 + (|(s.e : ℝ)| + |(s.f : ℝ)| * 0.3)*0.00000002 :=
      add_le_add (mul_le_mul (bound _ _) hu (abs_nonneg _) (by positivity))
        (mul_le_mul (bound _ _) hv (abs_nonneg _) (by positivity))
    _ = radius s := by unfold radius; ring

end
end Riesz10S3.ScalarShell
