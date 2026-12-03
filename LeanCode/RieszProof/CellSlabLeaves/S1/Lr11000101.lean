import RieszProof.CellSlabData.S1

namespace Riesz10S3.CellCert.SlabRects.S1
open Riesz10S3 ScalarBivar CellCert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem leaf_r11000101 : FastRect.leaf data ⟨(341/400),(3067/3200),(657/200),(357/100)⟩ = true := by
  decide +kernel

theorem leaf_r11000101_positive {y x : ℝ} (hyl : (341/400) ≤ y) (hyh : y ≤ (3067/3200))
    (hxl : (657/200) ≤ x) (hxh : x ≤ (357/100)) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.leaf_sound leaf_r11000101
    (by norm_num at hyl ⊢; exact hyl) (by norm_num at hyh ⊢; exact hyh)
    (by norm_num at hxl ⊢; exact hxl) (by norm_num at hxh ⊢; exact hxh)
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hden : (0 : ℝ) < den := by exact_mod_cast (show 0 < den by decide +kernel)
  have hh := (mul_nonneg_iff_of_pos_left hden).mp h
  norm_num at hh
  linarith

end Riesz10S3.CellCert.SlabRects.S1
