import RieszProof.CellCertSlabRebox
import RieszProof.CellSlabLeaves.S0.Lr00
import RieszProof.CellSlabLeaves.S0.Lr010000
import RieszProof.CellSlabLeaves.S0.Lr010001
import RieszProof.CellSlabLeaves.S0.Lr01001
import RieszProof.CellSlabLeaves.S0.Lr0101
import RieszProof.CellSlabLeaves.S0.Lr0110
import RieszProof.CellSlabLeaves.S0.Lr0111
import RieszProof.CellSlabLeaves.S0.Lr10
import RieszProof.CellSlabLeaves.S0.Lr1100
import RieszProof.CellSlabLeaves.S0.Lr1101
import RieszProof.CellSlabLeaves.S0.Lr111000
import RieszProof.CellSlabLeaves.S0.Lr111001
import RieszProof.CellSlabLeaves.S0.Lr111010
import RieszProof.CellSlabLeaves.S0.Lr111011
import RieszProof.CellSlabLeaves.S0.Lr1111

namespace Riesz10S3.CellCert.SlabRects.S0
open Riesz10S3 ScalarBivar CellCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FastRect.check data box tree = true := by
  exact (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r00 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r010000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r010001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (FastRect.leaf_rebox leaf_r01001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (FastRect.leaf_rebox leaf_r0101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r0110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r0111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r1100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r1101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r111000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r111001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r111010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r111011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩), (FastRect.leaf_rebox leaf_r1111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩)⟩)

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.check_sound tree checked hyl hyh hxl hxh
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hd : (0 : ℝ) < den := by norm_num [den]
  have hz := (mul_nonneg_iff_of_pos_left hd).mp h
  norm_num at hz
  linarith

end Riesz10S3.CellCert.SlabRects.S0
