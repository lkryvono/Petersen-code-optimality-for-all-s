import RieszProof.CellWindowLeaves.G003L000
import RieszProof.CellWindowLeaves.G003L001
import RieszProof.CellWindowLeaves.G003L002
import RieszProof.CellWindowLeaves.G003L003
namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0030_checked : FastRect.check (mixed Base.den p0030.den Base.data p0030.data) p0030.box p0030_tree = true :=
  p0030_l0000

def p0030_verified : VerifiedPayload := ⟨p0030, by decide +kernel, FastRect.check_sound p0030_tree p0030_checked⟩

private theorem p0031_checked : FastRect.check (mixed Base.den p0031.den Base.data p0031.data) p0031.box p0031_tree = true :=
  p0031_l0000

def p0031_verified : VerifiedPayload := ⟨p0031, by decide +kernel, FastRect.check_sound p0031_tree p0031_checked⟩

private theorem p0032_checked : FastRect.check (mixed Base.den p0032.den Base.data p0032.data) p0032.box p0032_tree = true :=
  p0032_l0000

def p0032_verified : VerifiedPayload := ⟨p0032, by decide +kernel, FastRect.check_sound p0032_tree p0032_checked⟩

private theorem p0033_checked : FastRect.check (mixed Base.den p0033.den Base.data p0033.data) p0033.box p0033_tree = true :=
  p0033_l0000

def p0033_verified : VerifiedPayload := ⟨p0033, by decide +kernel, FastRect.check_sound p0033_tree p0033_checked⟩

private theorem p0034_checked : FastRect.check (mixed Base.den p0034.den Base.data p0034.data) p0034.box p0034_tree = true :=
  p0034_l0000

def p0034_verified : VerifiedPayload := ⟨p0034, by decide +kernel, FastRect.check_sound p0034_tree p0034_checked⟩

private theorem p0035_checked : FastRect.check (mixed Base.den p0035.den Base.data p0035.data) p0035.box p0035_tree = true :=
  p0035_l0000

def p0035_verified : VerifiedPayload := ⟨p0035, by decide +kernel, FastRect.check_sound p0035_tree p0035_checked⟩

private theorem p0036_checked : FastRect.check (mixed Base.den p0036.den Base.data p0036.data) p0036.box p0036_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0036_l0000, p0036_l0001⟩), p0036_l0002⟩), p0036_l0003⟩), p0036_l0004⟩)

def p0036_verified : VerifiedPayload := ⟨p0036, by decide +kernel, FastRect.check_sound p0036_tree p0036_checked⟩

private theorem p0037_checked : FastRect.check (mixed Base.den p0037.den Base.data p0037.data) p0037.box p0037_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0037_l0000, p0037_l0001⟩), p0037_l0002⟩), p0037_l0003⟩), p0037_l0004⟩)

def p0037_verified : VerifiedPayload := ⟨p0037, by decide +kernel, FastRect.check_sound p0037_tree p0037_checked⟩

private theorem p0038_checked : FastRect.check (mixed Base.den p0038.den Base.data p0038.data) p0038.box p0038_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0038_l0000, p0038_l0001⟩), p0038_l0002⟩), p0038_l0003⟩), p0038_l0004⟩)

def p0038_verified : VerifiedPayload := ⟨p0038, by decide +kernel, FastRect.check_sound p0038_tree p0038_checked⟩

private theorem p0039_checked : FastRect.check (mixed Base.den p0039.den Base.data p0039.data) p0039.box p0039_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0039_l0000, p0039_l0001⟩), p0039_l0002⟩), p0039_l0003⟩), p0039_l0004⟩)

def p0039_verified : VerifiedPayload := ⟨p0039, by decide +kernel, FastRect.check_sound p0039_tree p0039_checked⟩

end
end Riesz10S3.CellCert.WindowPoly
