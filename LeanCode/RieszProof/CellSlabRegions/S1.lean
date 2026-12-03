import RieszProof.CellCertSlabRebox
import RieszProof.CellSlabLeaves.S1.Lr000
import RieszProof.CellSlabLeaves.S1.Lr0010
import RieszProof.CellSlabLeaves.S1.Lr00110
import RieszProof.CellSlabLeaves.S1.Lr001110
import RieszProof.CellSlabLeaves.S1.Lr001111
import RieszProof.CellSlabLeaves.S1.Lr0100
import RieszProof.CellSlabLeaves.S1.Lr0101
import RieszProof.CellSlabLeaves.S1.Lr01100
import RieszProof.CellSlabLeaves.S1.Lr011010
import RieszProof.CellSlabLeaves.S1.Lr01101100
import RieszProof.CellSlabLeaves.S1.Lr01101101
import RieszProof.CellSlabLeaves.S1.Lr01101110
import RieszProof.CellSlabLeaves.S1.Lr01101111
import RieszProof.CellSlabLeaves.S1.Lr0111
import RieszProof.CellSlabLeaves.S1.Lr1000
import RieszProof.CellSlabLeaves.S1.Lr100100
import RieszProof.CellSlabLeaves.S1.Lr100101
import RieszProof.CellSlabLeaves.S1.Lr10011
import RieszProof.CellSlabLeaves.S1.Lr1010
import RieszProof.CellSlabLeaves.S1.Lr1011
import RieszProof.CellSlabLeaves.S1.Lr110000
import RieszProof.CellSlabLeaves.S1.Lr11000100
import RieszProof.CellSlabLeaves.S1.Lr11000101
import RieszProof.CellSlabLeaves.S1.Lr11000110
import RieszProof.CellSlabLeaves.S1.Lr11000111
import RieszProof.CellSlabLeaves.S1.Lr110010
import RieszProof.CellSlabLeaves.S1.Lr110011
import RieszProof.CellSlabLeaves.S1.Lr1101
import RieszProof.CellSlabLeaves.S1.Lr111000
import RieszProof.CellSlabLeaves.S1.Lr111001
import RieszProof.CellSlabLeaves.S1.Lr111010
import RieszProof.CellSlabLeaves.S1.Lr111011
import RieszProof.CellSlabLeaves.S1.Lr1111

namespace Riesz10S3.CellCert.SlabRects.S1
open Riesz10S3 ScalarBivar CellCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FastRect.check data box tree = true := by
  exact (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r0010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r00110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r001110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r001111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r0100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r0101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r01100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r011010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r01101100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r01101101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r01101110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r01101111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩)⟩), (FastRect.leaf_rebox leaf_r0111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r1000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r100100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r100101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (FastRect.leaf_rebox leaf_r10011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r1010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r1011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r110000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r11000100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r11000101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r11000110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r11000111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r110010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r110011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩), (FastRect.leaf_rebox leaf_r1101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r111000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r111001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩), (Bool.and_eq_true_iff.mpr ⟨(FastRect.leaf_rebox leaf_r111010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)), (FastRect.leaf_rebox leaf_r111011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩), (FastRect.leaf_rebox leaf_r1111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩)⟩)⟩)⟩)

theorem positive {y x : ℝ} (hyl : box.yl ≤ y) (hyh : y ≤ box.yh)
    (hxl : box.xl ≤ x) (hxh : x ≤ box.xh) : 0 < eval source y x := by
  have h : 0 ≤ intEval data y x := FastRect.check_sound tree checked hyl hyh hxl hxh
  rw [intBind_sound den y x data _ binding, eval_sub, eval_C] at h
  have hd : (0 : ℝ) < den := by norm_num [den]
  have hz := (mul_nonneg_iff_of_pos_left hd).mp h
  norm_num at hz
  linarith

end Riesz10S3.CellCert.SlabRects.S1
