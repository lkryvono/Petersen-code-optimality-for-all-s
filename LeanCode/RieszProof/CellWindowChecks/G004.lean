import RieszProof.CellWindowCompactData.P0045
import RieszProof.CellWindowCompactData.P0046
import RieszProof.CellWindowCompactData.P0047
import RieszProof.CellWindowCompactData.P0048
import RieszProof.CellWindowCompactData.P0049
import RieszProof.CellWindowLeaves.G004L000
import RieszProof.CellWindowLeaves.G004L001
import RieszProof.CellWindowLeaves.G004L002
import RieszProof.CellWindowLeaves.G004L003
import RieszProof.CellWindowLeaves.G004L004
import RieszProof.CellWindowLeaves.G004L005
import RieszProof.CellWindowLeaves.G004L006
import RieszProof.CellWindowLeaves.G004L007

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0040_checked : FastRect.check (mixed Base.den p0040.den Base.data p0040.data) p0040.box p0040_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0040_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0040_l0001, p0040_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0040_l0003, p0040_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0040_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0040_l0006, p0040_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0040_l0008, p0040_l0009⟩)⟩)⟩)⟩)

def p0040_verified : VerifiedPayload := ⟨p0040, by decide +kernel, FastRect.check_sound p0040_tree p0040_checked⟩

private theorem p0041_checked : FastRect.check (mixed Base.den p0041.den Base.data p0041.data) p0041.box p0041_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0041_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0041_l0001, p0041_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0041_l0003, p0041_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0041_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0041_l0006, p0041_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0041_l0008, p0041_l0009⟩)⟩)⟩)⟩)

def p0041_verified : VerifiedPayload := ⟨p0041, by decide +kernel, FastRect.check_sound p0041_tree p0041_checked⟩

private theorem p0042_checked : FastRect.check (mixed Base.den p0042.den Base.data p0042.data) p0042.box p0042_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0042_l0000, p0042_l0001⟩), p0042_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0042_l0003, p0042_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0042_l0005, p0042_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0042_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0042_l0008, p0042_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0042_l0010, p0042_l0011⟩)⟩)⟩)⟩)

def p0042_verified : VerifiedPayload := ⟨p0042, by decide +kernel, FastRect.check_sound p0042_tree p0042_checked⟩

private theorem p0043_checked : FastRect.check (mixed Base.den p0043.den Base.data p0043.data) p0043.box p0043_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0043_l0000, p0043_l0001⟩), p0043_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0043_l0003, p0043_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0043_l0005, p0043_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0043_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0043_l0008, p0043_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0043_l0010, p0043_l0011⟩)⟩)⟩)⟩)

def p0043_verified : VerifiedPayload := ⟨p0043, by decide +kernel, FastRect.check_sound p0043_tree p0043_checked⟩

private theorem p0044_checked : FastRect.check (mixed Base.den p0044.den Base.data p0044.data) p0044.box p0044_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0044_l0000, p0044_l0001⟩), (Bool.and_eq_true_iff.mpr ⟨p0044_l0002, p0044_l0003⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0044_l0004, p0044_l0005⟩), (Bool.and_eq_true_iff.mpr ⟨p0044_l0006, p0044_l0007⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0044_l0008, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0044_l0009, p0044_l0010⟩), (Bool.and_eq_true_iff.mpr ⟨p0044_l0011, p0044_l0012⟩)⟩)⟩)⟩)

def p0044_verified : VerifiedPayload := ⟨p0044, by decide +kernel, FastRect.check_sound p0044_tree p0044_checked⟩

def p0045_verified : VerifiedPayload := Compact.p0045Verified

def p0046_verified : VerifiedPayload := Compact.p0046Verified

def p0047_verified : VerifiedPayload := Compact.p0047Verified

def p0048_verified : VerifiedPayload := Compact.p0048Verified

def p0049_verified : VerifiedPayload := Compact.p0049Verified
end
end Riesz10S3.CellCert.WindowPoly
