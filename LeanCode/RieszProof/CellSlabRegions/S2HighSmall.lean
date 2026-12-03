import RieszProof.CellSlabLeaves.S2HighSmall.Lr

namespace Riesz10S3.CellCert.SlabRects.S2HighSmall
open Riesz10S3 ScalarBivar CellCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FastRect.check data box tree = true := by
  exact leaf_r

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.check_sound tree checked hyl hyh hxl hxh
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hd : (0 : ℝ) < den := by norm_num [den]
  have hz := (mul_nonneg_iff_of_pos_left hd).mp h
  norm_num at hz
  linarith

end Riesz10S3.CellCert.SlabRects.S2HighSmall
