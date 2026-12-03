import RieszProof.CellWindowLeaves.G022L000
import RieszProof.CellWindowLeaves.G022L001
import RieszProof.CellWindowLeaves.G022L002
import RieszProof.CellWindowLeaves.G022L003
import RieszProof.CellWindowLeaves.G022L004
import RieszProof.CellWindowLeaves.G022L005
import RieszProof.CellWindowLeaves.G022L006
namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0220_checked : FastRect.check (mixed Base.den p0220.den Base.data p0220.data) p0220.box p0220_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0220_l0000, p0220_l0001⟩), p0220_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0220_l0003, p0220_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0220_l0005, p0220_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0220_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0220_l0008, p0220_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0220_l0010, p0220_l0011⟩)⟩)⟩)⟩)

def p0220_verified : VerifiedPayload := ⟨p0220, by decide +kernel, FastRect.check_sound p0220_tree p0220_checked⟩

private theorem p0221_checked : FastRect.check (mixed Base.den p0221.den Base.data p0221.data) p0221.box p0221_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0221_l0000, p0221_l0001⟩), p0221_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0221_l0003, p0221_l0004⟩), (Bool.and_eq_true_iff.mpr ⟨p0221_l0005, p0221_l0006⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0221_l0007, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0221_l0008, p0221_l0009⟩), (Bool.and_eq_true_iff.mpr ⟨p0221_l0010, p0221_l0011⟩)⟩)⟩)⟩)

def p0221_verified : VerifiedPayload := ⟨p0221, by decide +kernel, FastRect.check_sound p0221_tree p0221_checked⟩

private theorem p0222_checked : FastRect.check (mixed Base.den p0222.den Base.data p0222.data) p0222.box p0222_tree = true :=
  p0222_l0000

def p0222_verified : VerifiedPayload := ⟨p0222, by decide +kernel, FastRect.check_sound p0222_tree p0222_checked⟩

private theorem p0223_checked : FastRect.check (mixed Base.den p0223.den Base.data p0223.data) p0223.box p0223_tree = true :=
  p0223_l0000

def p0223_verified : VerifiedPayload := ⟨p0223, by decide +kernel, FastRect.check_sound p0223_tree p0223_checked⟩

private theorem p0224_checked : FastRect.check (mixed Base.den p0224.den Base.data p0224.data) p0224.box p0224_tree = true :=
  p0224_l0000

def p0224_verified : VerifiedPayload := ⟨p0224, by decide +kernel, FastRect.check_sound p0224_tree p0224_checked⟩

private theorem p0225_checked : FastRect.check (mixed Base.den p0225.den Base.data p0225.data) p0225.box p0225_tree = true :=
  p0225_l0000

def p0225_verified : VerifiedPayload := ⟨p0225, by decide +kernel, FastRect.check_sound p0225_tree p0225_checked⟩

private theorem p0226_checked : FastRect.check (mixed Base.den p0226.den Base.data p0226.data) p0226.box p0226_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0226_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0226_l0001, p0226_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0226_l0003, p0226_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0226_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0226_l0006, p0226_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0226_l0008, p0226_l0009⟩)⟩)⟩)⟩)

def p0226_verified : VerifiedPayload := ⟨p0226, by decide +kernel, FastRect.check_sound p0226_tree p0226_checked⟩

private theorem p0227_checked : FastRect.check (mixed Base.den p0227.den Base.data p0227.data) p0227.box p0227_tree = true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0227_l0000, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0227_l0001, p0227_l0002⟩), (Bool.and_eq_true_iff.mpr ⟨p0227_l0003, p0227_l0004⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨p0227_l0005, (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0227_l0006, p0227_l0007⟩), (Bool.and_eq_true_iff.mpr ⟨p0227_l0008, p0227_l0009⟩)⟩)⟩)⟩)

def p0227_verified : VerifiedPayload := ⟨p0227, by decide +kernel, FastRect.check_sound p0227_tree p0227_checked⟩

private theorem p0228_checked : FastRect.check (mixed Base.den p0228.den Base.data p0228.data) p0228.box p0228_tree = true :=
  p0228_l0000

def p0228_verified : VerifiedPayload := ⟨p0228, by decide +kernel, FastRect.check_sound p0228_tree p0228_checked⟩

private theorem p0229_checked : FastRect.check (mixed Base.den p0229.den Base.data p0229.data) p0229.box p0229_tree = true :=
  p0229_l0000

def p0229_verified : VerifiedPayload := ⟨p0229, by decide +kernel, FastRect.check_sound p0229_tree p0229_checked⟩

end
end Riesz10S3.CellCert.WindowPoly
