import RieszProof.CellWindowCompactData.P0236
import RieszProof.CellWindowCompactData.P0237
import RieszProof.CellWindowCompactData.P0238
import RieszProof.CellWindowCompactData.P0239
import RieszProof.CellWindowLeaves.G023L000
import RieszProof.CellWindowLeaves.G023L001
import RieszProof.CellWindowLeaves.G023L002
import RieszProof.CellWindowLeaves.G023L003
import RieszProof.CellWindowLeaves.G023L004
import RieszProof.CellWindowLeaves.G023L005

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0230_checked : FastRect.check (mixed Base.den p0230.den Base.data p0230.data) p0230.box p0230_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0230_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0230_l0001, p0230_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0230_l0003, p0230_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0230_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0230_l0006, p0230_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0230_l0008, p0230_l0009⟩)⟩)⟩)⟩)

def p0230_verified : VerifiedPayload := ⟨p0230, by decide +kernel, FastRect.check_sound p0230_tree p0230_checked⟩

private theorem p0231_checked : FastRect.check (mixed Base.den p0231.den Base.data p0231.data) p0231.box p0231_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0231_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0231_l0001, p0231_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0231_l0003, p0231_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0231_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0231_l0006, p0231_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0231_l0008, p0231_l0009⟩)⟩)⟩)⟩)

def p0231_verified : VerifiedPayload := ⟨p0231, by decide +kernel, FastRect.check_sound p0231_tree p0231_checked⟩

private theorem p0232_checked : FastRect.check (mixed Base.den p0232.den Base.data p0232.data) p0232.box p0232_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0232_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0232_l0001, p0232_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0232_l0003, p0232_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0232_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0232_l0006, p0232_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0232_l0008, p0232_l0009⟩)⟩)⟩)⟩)

def p0232_verified : VerifiedPayload := ⟨p0232, by decide +kernel, FastRect.check_sound p0232_tree p0232_checked⟩

private theorem p0233_checked : FastRect.check (mixed Base.den p0233.den Base.data p0233.data) p0233.box p0233_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0233_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0233_l0001, p0233_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0233_l0003, p0233_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0233_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0233_l0006, p0233_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0233_l0008, p0233_l0009⟩)⟩)⟩)⟩)

def p0233_verified : VerifiedPayload := ⟨p0233, by decide +kernel, FastRect.check_sound p0233_tree p0233_checked⟩

private theorem p0234_checked : FastRect.check (mixed Base.den p0234.den Base.data p0234.data) p0234.box p0234_tree = true :=
  p0234_l0000

def p0234_verified : VerifiedPayload := ⟨p0234, by decide +kernel, FastRect.check_sound p0234_tree p0234_checked⟩

private theorem p0235_checked : FastRect.check (mixed Base.den p0235.den Base.data p0235.data) p0235.box p0235_tree = true :=
  p0235_l0000

def p0235_verified : VerifiedPayload := ⟨p0235, by decide +kernel, FastRect.check_sound p0235_tree p0235_checked⟩

def p0236_verified : VerifiedPayload := Compact.p0236Verified

def p0237_verified : VerifiedPayload := Compact.p0237Verified

def p0238_verified : VerifiedPayload := Compact.p0238Verified

def p0239_verified : VerifiedPayload := Compact.p0239Verified
end
end Riesz10S3.CellCert.WindowPoly
