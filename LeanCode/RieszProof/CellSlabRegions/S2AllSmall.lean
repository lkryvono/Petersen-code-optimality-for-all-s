import RieszProof.CellCertSlabRebox
import RieszProof.CellSlabLeaves.S2AllSmall.Lr00
import RieszProof.CellSlabLeaves.S2AllSmall.Lr0100
import RieszProof.CellSlabLeaves.S2AllSmall.Lr0101
import RieszProof.CellSlabLeaves.S2AllSmall.Lr0110
import RieszProof.CellSlabLeaves.S2AllSmall.Lr0111
import RieszProof.CellSlabLeaves.S2AllSmall.Lr10
import RieszProof.CellSlabLeaves.S2AllSmall.Lr1100
import RieszProof.CellSlabLeaves.S2AllSmall.Lr1101
import RieszProof.CellSlabLeaves.S2AllSmall.Lr1110
import RieszProof.CellSlabLeaves.S2AllSmall.Lr1111

namespace Riesz10S3.CellCert.SlabRects.S2AllSmall
open Riesz10S3 ScalarBivar CellCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FastRect.check data box tree = true := by
  exact (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r00 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r0100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r0101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r0110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r0111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r1100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r1101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r1110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r1111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩)⟩)

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.check_sound tree checked hyl hyh hxl hxh
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hd : (0 : ℝ) < den := by norm_num [den]
  have hz := (mul_nonneg_iff_of_pos_left hd).mp h
  norm_num at hz
  linarith

end Riesz10S3.CellCert.SlabRects.S2AllSmall
