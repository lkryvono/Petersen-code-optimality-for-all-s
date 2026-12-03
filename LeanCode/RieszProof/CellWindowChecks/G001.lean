import RieszProof.CellWindowCompactData.P0019
import RieszProof.CellWindowLeaves.G001L000
import RieszProof.CellWindowLeaves.G001L001
import RieszProof.CellWindowLeaves.G001L002
import RieszProof.CellWindowLeaves.G001L003
import RieszProof.CellWindowLeaves.G001L004
import RieszProof.CellWindowLeaves.G001L005
import RieszProof.CellWindowLeaves.G001L006
import RieszProof.CellWindowLeaves.G001L007
import RieszProof.CellWindowLeaves.G001L008
import RieszProof.CellWindowLeaves.G001L009
import RieszProof.CellWindowLeaves.G001L010
import RieszProof.CellWindowLeaves.G001L011
import RieszProof.CellWindowLeaves.G001L012

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0010_checked : FastRect.check (mixed Base.den p0010.den Base.data p0010.data) p0010.box p0010_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0010_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0010_l0001, p0010_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0010_l0003, p0010_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0010_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0010_l0006, p0010_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0010_l0008, p0010_l0009⟩)⟩)⟩)⟩)

def p0010_verified : VerifiedPayload := ⟨p0010, by decide +kernel, FastRect.check_sound p0010_tree p0010_checked⟩

private theorem p0011_checked : FastRect.check (mixed Base.den p0011.den Base.data p0011.data) p0011.box p0011_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0011_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0011_l0001, p0011_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0011_l0003, p0011_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0011_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0011_l0006, p0011_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0011_l0008, p0011_l0009⟩)⟩)⟩)⟩)

def p0011_verified : VerifiedPayload := ⟨p0011, by decide +kernel, FastRect.check_sound p0011_tree p0011_checked⟩

private theorem p0012_checked : FastRect.check (mixed Base.den p0012.den Base.data p0012.data) p0012.box p0012_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0012_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0012_l0001, p0012_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0012_l0003, p0012_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0012_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0012_l0006, p0012_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0012_l0008, p0012_l0009⟩)⟩)⟩)⟩)

def p0012_verified : VerifiedPayload := ⟨p0012, by decide +kernel, FastRect.check_sound p0012_tree p0012_checked⟩

private theorem p0013_checked : FastRect.check (mixed Base.den p0013.den Base.data p0013.data) p0013.box p0013_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0013_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0013_l0001, p0013_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0013_l0003, p0013_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0013_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0013_l0006, p0013_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0013_l0008, p0013_l0009⟩)⟩)⟩)⟩)

def p0013_verified : VerifiedPayload := ⟨p0013, by decide +kernel, FastRect.check_sound p0013_tree p0013_checked⟩

private theorem p0014_checked : FastRect.check (mixed Base.den p0014.den Base.data p0014.data) p0014.box p0014_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0014_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0014_l0001, p0014_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0014_l0003, p0014_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0014_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0014_l0006, p0014_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0014_l0008, p0014_l0009⟩)⟩)⟩)⟩)

def p0014_verified : VerifiedPayload := ⟨p0014, by decide +kernel, FastRect.check_sound p0014_tree p0014_checked⟩

private theorem p0015_checked : FastRect.check (mixed Base.den p0015.den Base.data p0015.data) p0015.box p0015_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0015_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0015_l0001, p0015_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0015_l0003, p0015_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0015_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0015_l0006, p0015_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0015_l0008, p0015_l0009⟩)⟩)⟩)⟩)

def p0015_verified : VerifiedPayload := ⟨p0015, by decide +kernel, FastRect.check_sound p0015_tree p0015_checked⟩

private theorem p0016_checked : FastRect.check (mixed Base.den p0016.den Base.data p0016.data) p0016.box p0016_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0016_l0000, p0016_l0001⟩), p0016_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0016_l0003, p0016_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0016_l0005, p0016_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0016_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0016_l0008, p0016_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0016_l0010, p0016_l0011⟩)⟩)⟩)⟩)

def p0016_verified : VerifiedPayload := ⟨p0016, by decide +kernel, FastRect.check_sound p0016_tree p0016_checked⟩

private theorem p0017_checked : FastRect.check (mixed Base.den p0017.den Base.data p0017.data) p0017.box p0017_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0017_l0000, p0017_l0001⟩), p0017_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0017_l0003, p0017_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0017_l0005, p0017_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0017_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0017_l0008, p0017_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0017_l0010, p0017_l0011⟩)⟩)⟩)⟩)

def p0017_verified : VerifiedPayload := ⟨p0017, by decide +kernel, FastRect.check_sound p0017_tree p0017_checked⟩

private theorem p0018_checked : FastRect.check (mixed Base.den p0018.den Base.data p0018.data) p0018.box p0018_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0018_l0000, p0018_l0001⟩), (Bool.and_eq_true_iff.mpr ⟨p0018_l0002, p0018_l0003⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0018_l0004, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0018_l0005, p0018_l0006⟩), p0018_l0007⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0018_l0008, p0018_l0009⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0018_l0010, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0018_l0011, p0018_l0012⟩), (Bool.and_eq_true_iff.mpr ⟨p0018_l0013, p0018_l0014⟩)⟩)⟩)⟩)

def p0018_verified : VerifiedPayload := ⟨p0018, by decide +kernel, FastRect.check_sound p0018_tree p0018_checked⟩

def p0019_verified : VerifiedPayload := Compact.p0019Verified
end
end Riesz10S3.CellCert.WindowPoly
