import RieszProof.CellSlabData.S0

namespace Riesz10S3.CellCert.SlabRects.S0
open Riesz10S3 ScalarBivar CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem leaf_r111001 : FastRect.leaf data ⟨(1021/800),(2381/1600),(471/160),(1413/400)⟩ = true := by
  decide +kernel

theorem leaf_r111001_positive {y x : ℝ} (hyl : (1021/800) ≤ y) (hyh : y ≤ (2381/1600))
    (hxl : (471/160) ≤ x) (hxh : x ≤ (1413/400)) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.leaf_sound leaf_r111001
    (by norm_num at hyl ⊢; exact hyl) (by norm_num at hyh ⊢; exact hyh)
    (by norm_num at hxl ⊢; exact hxl) (by norm_num at hxh ⊢; exact hxh)
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hden : (0 : ℝ) < den := by exact_mod_cast (show 0 < den by decide +kernel)
  have hh := (mul_nonneg_iff_of_pos_left hden).mp h
  norm_num at hh
  linarith

end Riesz10S3.CellCert.SlabRects.S0
