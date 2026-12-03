import RieszProof.CellCertFastRect
import RieszProof.CellWindowData.G000

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem p0000_checked : FastRect.check (mixed Base.den p0000.den Base.data p0000.data) p0000.box p0000_tree = true := by decide +kernel

def p0000_verified : VerifiedPayload where
  toPayload := p0000
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0000_tree p0000_checked

private theorem p0001_checked : FastRect.check (mixed Base.den p0001.den Base.data p0001.data) p0001.box p0001_tree = true := by decide +kernel

def p0001_verified : VerifiedPayload where
  toPayload := p0001
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0001_tree p0001_checked

private theorem p0002_checked : FastRect.check (mixed Base.den p0002.den Base.data p0002.data) p0002.box p0002_tree = true := by decide +kernel

def p0002_verified : VerifiedPayload where
  toPayload := p0002
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0002_tree p0002_checked

private theorem p0003_checked : FastRect.check (mixed Base.den p0003.den Base.data p0003.data) p0003.box p0003_tree = true := by decide +kernel

def p0003_verified : VerifiedPayload where
  toPayload := p0003
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0003_tree p0003_checked

private theorem p0004_checked : FastRect.check (mixed Base.den p0004.den Base.data p0004.data) p0004.box p0004_tree = true := by decide +kernel

def p0004_verified : VerifiedPayload where
  toPayload := p0004
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0004_tree p0004_checked

private theorem p0005_checked : FastRect.check (mixed Base.den p0005.den Base.data p0005.data) p0005.box p0005_tree = true := by decide +kernel

def p0005_verified : VerifiedPayload where
  toPayload := p0005
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0005_tree p0005_checked

private theorem p0006_checked : FastRect.check (mixed Base.den p0006.den Base.data p0006.data) p0006.box p0006_tree = true := by decide +kernel

def p0006_verified : VerifiedPayload where
  toPayload := p0006
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0006_tree p0006_checked

private theorem p0007_checked : FastRect.check (mixed Base.den p0007.den Base.data p0007.data) p0007.box p0007_tree = true := by decide +kernel

def p0007_verified : VerifiedPayload where
  toPayload := p0007
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0007_tree p0007_checked

private theorem p0008_checked : FastRect.check (mixed Base.den p0008.den Base.data p0008.data) p0008.box p0008_tree = true := by decide +kernel

def p0008_verified : VerifiedPayload where
  toPayload := p0008
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0008_tree p0008_checked

private theorem p0009_checked : FastRect.check (mixed Base.den p0009.den Base.data p0009.data) p0009.box p0009_tree = true := by decide +kernel

def p0009_verified : VerifiedPayload where
  toPayload := p0009
  scale_pos := by decide +kernel
  nonneg := FastRect.check_sound p0009_tree p0009_checked

end
end Riesz10S3.CellCert.WindowPoly
