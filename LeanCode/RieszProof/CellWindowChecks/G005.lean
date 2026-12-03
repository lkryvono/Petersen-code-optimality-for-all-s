import RieszProof.CellWindowCompactData.P0054
import RieszProof.CellWindowCompactData.P0055
import RieszProof.CellWindowCompactData.P0056
import RieszProof.CellWindowCompactData.P0057
import RieszProof.CellWindowCompactData.P0058
import RieszProof.CellWindowCompactData.P0059
import RieszProof.CellWindowLeaves.G005L000
import RieszProof.CellWindowLeaves.G005L001
import RieszProof.CellWindowLeaves.G005L002
import RieszProof.CellWindowLeaves.G005L003
import RieszProof.CellWindowLeaves.G005L004
import RieszProof.CellWindowLeaves.G005L005

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0050_checked : FastRect.check (mixed Base.den p0050.den Base.data p0050.data) p0050.box p0050_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0050_l0000, p0050_l0001⟩), p0050_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0050_l0003, p0050_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0050_l0005, p0050_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0050_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0050_l0008, p0050_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0050_l0010, p0050_l0011⟩)⟩)⟩)⟩)

def p0050_verified : VerifiedPayload := ⟨p0050, by decide +kernel, FastRect.check_sound p0050_tree p0050_checked⟩

private theorem p0051_checked : FastRect.check (mixed Base.den p0051.den Base.data p0051.data) p0051.box p0051_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0051_l0000, p0051_l0001⟩), p0051_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0051_l0003, p0051_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0051_l0005, p0051_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0051_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0051_l0008, p0051_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0051_l0010, p0051_l0011⟩)⟩)⟩)⟩)

def p0051_verified : VerifiedPayload := ⟨p0051, by decide +kernel, FastRect.check_sound p0051_tree p0051_checked⟩

private theorem p0052_checked : FastRect.check (mixed Base.den p0052.den Base.data p0052.data) p0052.box p0052_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0052_l0000, p0052_l0001⟩), p0052_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0052_l0003, p0052_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0052_l0005, p0052_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0052_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0052_l0008, p0052_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0052_l0010, p0052_l0011⟩)⟩)⟩)⟩)

def p0052_verified : VerifiedPayload := ⟨p0052, by decide +kernel, FastRect.check_sound p0052_tree p0052_checked⟩

private theorem p0053_checked : FastRect.check (mixed Base.den p0053.den Base.data p0053.data) p0053.box p0053_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0053_l0000, p0053_l0001⟩), p0053_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0053_l0003, p0053_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0053_l0005, p0053_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0053_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0053_l0008, p0053_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0053_l0010, p0053_l0011⟩)⟩)⟩)⟩)

def p0053_verified : VerifiedPayload := ⟨p0053, by decide +kernel, FastRect.check_sound p0053_tree p0053_checked⟩

def p0054_verified : VerifiedPayload := Compact.p0054Verified

def p0055_verified : VerifiedPayload := Compact.p0055Verified

def p0056_verified : VerifiedPayload := Compact.p0056Verified

def p0057_verified : VerifiedPayload := Compact.p0057Verified

def p0058_verified : VerifiedPayload := Compact.p0058Verified

def p0059_verified : VerifiedPayload := Compact.p0059Verified
end
end Riesz10S3.CellCert.WindowPoly
