import RieszProof.CellSlabData.S2AllSmall

namespace Riesz10S3.CellCert.SlabRects.S2AllSmall
open Riesz10S3 ScalarBivar CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem leaf_r1101 : FastRect.leaf data ⟨(11/50),(13/50),(1443/400),(471/100)⟩ = true := by
  decide +kernel

theorem leaf_r1101_positive {y x : ℝ} (hyl : (11/50) ≤ y) (hyh : y ≤ (13/50))
    (hxl : (1443/400) ≤ x) (hxh : x ≤ (471/100)) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.leaf_sound leaf_r1101
    (by norm_num at hyl ⊢; exact hyl) (by norm_num at hyh ⊢; exact hyh)
    (by norm_num at hxl ⊢; exact hxl) (by norm_num at hxh ⊢; exact hxh)
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hden : (0 : ℝ) < den := by exact_mod_cast (show 0 < den by decide +kernel)
  have hh := (mul_nonneg_iff_of_pos_left hden).mp h
  norm_num at hh
  linarith

end Riesz10S3.CellCert.SlabRects.S2AllSmall
