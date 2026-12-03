import RieszProof.CellCertCensusData
import Certificates.CellEC10.Cert
import Certificates.CellEC4.Cert
import Certificates.CellEC4C4.Cert
import Certificates.CellEC4C4P2.Cert
import Certificates.CellEC4P2.Cert
import Certificates.CellEC4P2P2.Cert
import Certificates.CellEC4P2P2P2.Cert
import Certificates.CellEC4P3.Cert
import Certificates.CellEC4P3P2.Cert
import Certificates.CellEC4P3P3.Cert
import Certificates.CellEC4P4.Cert
import Certificates.CellEC4P4P2.Cert
import Certificates.CellEC4P5.Cert
import Certificates.CellEC4P6.Cert
import Certificates.CellEC5.Cert
import Certificates.CellEC5C4.Cert
import Certificates.CellEC5P2.Cert
import Certificates.CellEC5P2P2.Cert
import Certificates.CellEC5P3.Cert
import Certificates.CellEC5P3P2.Cert
import Certificates.CellEC5P4.Cert
import Certificates.CellEC5P5.Cert
import Certificates.CellEC6.Cert
import Certificates.CellEC6C4.Cert
import Certificates.CellEC6P2.Cert
import Certificates.CellEC6P2P2.Cert
import Certificates.CellEC6P3.Cert
import Certificates.CellEC6P4.Cert
import Certificates.CellEC7.Cert
import Certificates.CellEC7P2.Cert
import Certificates.CellEC7P3.Cert
import Certificates.CellEC8.Cert
import Certificates.CellEC8P2.Cert
import Certificates.CellEC9.Cert
import Certificates.CellEP10.Cert
import Certificates.CellEP2.Cert
import Certificates.CellEP2P2.Cert
import Certificates.CellEP2P2P2.Cert
import Certificates.CellEP2P2P2P2.Cert
import Certificates.CellEP2P2P2P2P2.Cert
import Certificates.CellEP3.Cert
import Certificates.CellEP3P2.Cert
import Certificates.CellEP3P2P2.Cert
import Certificates.CellEP3P2P2P2.Cert
import Certificates.CellEP3P3.Cert
import Certificates.CellEP3P3P2.Cert
import Certificates.CellEP3P3P2P2.Cert
import Certificates.CellEP3P3P3.Cert
import Certificates.CellEP4.Cert
import Certificates.CellEP4P2.Cert
import Certificates.CellEP4P2P2.Cert
import Certificates.CellEP4P2P2P2.Cert
import Certificates.CellEP4P3.Cert
import Certificates.CellEP4P3P2.Cert
import Certificates.CellEP4P3P3.Cert
import Certificates.CellEP4P4.Cert
import Certificates.CellEP4P4P2.Cert
import Certificates.CellEP5.Cert
import Certificates.CellEP5P2.Cert
import Certificates.CellEP5P2P2.Cert
import Certificates.CellEP5P3.Cert
import Certificates.CellEP5P3P2.Cert
import Certificates.CellEP5P4.Cert
import Certificates.CellEP5P5.Cert
import Certificates.CellEP6.Cert
import Certificates.CellEP6P2.Cert
import Certificates.CellEP6P2P2.Cert
import Certificates.CellEP6P3.Cert
import Certificates.CellEP6P4.Cert
import Certificates.CellEP7.Cert
import Certificates.CellEP7P2.Cert
import Certificates.CellEP7P3.Cert
import Certificates.CellEP8.Cert
import Certificates.CellEP8P2.Cert
import Certificates.CellEP9.Cert
import Certificates.CellK13.Cert
import Certificates.CellP.Cert
import Certificates.CellQ.Cert
import Certificates.CellS0.Cert
import Certificates.CellS1.Cert
import Certificates.CellS2.Cert
import Certificates.CellX.Cert

namespace Riesz10S3.CellCert

open S3N10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def Cell.cert : Cell → Cert
  | .EC10 => N10Cert.EC10.cert
  | .EC4 => N10Cert.EC4.cert
  | .EC4C4 => N10Cert.EC4C4.cert
  | .EC4C4P2 => N10Cert.EC4C4P2.cert
  | .EC4P2 => N10Cert.EC4P2.cert
  | .EC4P2P2 => N10Cert.EC4P2P2.cert
  | .EC4P2P2P2 => N10Cert.EC4P2P2P2.cert
  | .EC4P3 => N10Cert.EC4P3.cert
  | .EC4P3P2 => N10Cert.EC4P3P2.cert
  | .EC4P3P3 => N10Cert.EC4P3P3.cert
  | .EC4P4 => N10Cert.EC4P4.cert
  | .EC4P4P2 => N10Cert.EC4P4P2.cert
  | .EC4P5 => N10Cert.EC4P5.cert
  | .EC4P6 => N10Cert.EC4P6.cert
  | .EC5 => N10Cert.EC5.cert
  | .EC5C4 => N10Cert.EC5C4.cert
  | .EC5P2 => N10Cert.EC5P2.cert
  | .EC5P2P2 => N10Cert.EC5P2P2.cert
  | .EC5P3 => N10Cert.EC5P3.cert
  | .EC5P3P2 => N10Cert.EC5P3P2.cert
  | .EC5P4 => N10Cert.EC5P4.cert
  | .EC5P5 => N10Cert.EC5P5.cert
  | .EC6 => N10Cert.EC6.cert
  | .EC6C4 => N10Cert.EC6C4.cert
  | .EC6P2 => N10Cert.EC6P2.cert
  | .EC6P2P2 => N10Cert.EC6P2P2.cert
  | .EC6P3 => N10Cert.EC6P3.cert
  | .EC6P4 => N10Cert.EC6P4.cert
  | .EC7 => N10Cert.EC7.cert
  | .EC7P2 => N10Cert.EC7P2.cert
  | .EC7P3 => N10Cert.EC7P3.cert
  | .EC8 => N10Cert.EC8.cert
  | .EC8P2 => N10Cert.EC8P2.cert
  | .EC9 => N10Cert.EC9.cert
  | .EP10 => N10Cert.EP10.cert
  | .EP2 => N10Cert.EP2.cert
  | .EP2P2 => N10Cert.EP2P2.cert
  | .EP2P2P2 => N10Cert.EP2P2P2.cert
  | .EP2P2P2P2 => N10Cert.EP2P2P2P2.cert
  | .EP2P2P2P2P2 => N10Cert.EP2P2P2P2P2.cert
  | .EP3 => N10Cert.EP3.cert
  | .EP3P2 => N10Cert.EP3P2.cert
  | .EP3P2P2 => N10Cert.EP3P2P2.cert
  | .EP3P2P2P2 => N10Cert.EP3P2P2P2.cert
  | .EP3P3 => N10Cert.EP3P3.cert
  | .EP3P3P2 => N10Cert.EP3P3P2.cert
  | .EP3P3P2P2 => N10Cert.EP3P3P2P2.cert
  | .EP3P3P3 => N10Cert.EP3P3P3.cert
  | .EP4 => N10Cert.EP4.cert
  | .EP4P2 => N10Cert.EP4P2.cert
  | .EP4P2P2 => N10Cert.EP4P2P2.cert
  | .EP4P2P2P2 => N10Cert.EP4P2P2P2.cert
  | .EP4P3 => N10Cert.EP4P3.cert
  | .EP4P3P2 => N10Cert.EP4P3P2.cert
  | .EP4P3P3 => N10Cert.EP4P3P3.cert
  | .EP4P4 => N10Cert.EP4P4.cert
  | .EP4P4P2 => N10Cert.EP4P4P2.cert
  | .EP5 => N10Cert.EP5.cert
  | .EP5P2 => N10Cert.EP5P2.cert
  | .EP5P2P2 => N10Cert.EP5P2P2.cert
  | .EP5P3 => N10Cert.EP5P3.cert
  | .EP5P3P2 => N10Cert.EP5P3P2.cert
  | .EP5P4 => N10Cert.EP5P4.cert
  | .EP5P5 => N10Cert.EP5P5.cert
  | .EP6 => N10Cert.EP6.cert
  | .EP6P2 => N10Cert.EP6P2.cert
  | .EP6P2P2 => N10Cert.EP6P2P2.cert
  | .EP6P3 => N10Cert.EP6P3.cert
  | .EP6P4 => N10Cert.EP6P4.cert
  | .EP7 => N10Cert.EP7.cert
  | .EP7P2 => N10Cert.EP7P2.cert
  | .EP7P3 => N10Cert.EP7P3.cert
  | .EP8 => N10Cert.EP8.cert
  | .EP8P2 => N10Cert.EP8P2.cert
  | .EP9 => N10Cert.EP9.cert
  | .K13 => N10Cert.K13.cert
  | .P => N10Cert.P.cert
  | .Q => N10Cert.Q.cert
  | .S0 => N10Cert.S0.cert
  | .S1 => N10Cert.S1.cert
  | .S2 => N10Cert.S2.cert
  | .X => N10Cert.X.cert

noncomputable def Cell.lab : Cell → Lab
  | .EC10 => N10Cert.EC10.lab
  | .EC4 => N10Cert.EC4.lab
  | .EC4C4 => N10Cert.EC4C4.lab
  | .EC4C4P2 => N10Cert.EC4C4P2.lab
  | .EC4P2 => N10Cert.EC4P2.lab
  | .EC4P2P2 => N10Cert.EC4P2P2.lab
  | .EC4P2P2P2 => N10Cert.EC4P2P2P2.lab
  | .EC4P3 => N10Cert.EC4P3.lab
  | .EC4P3P2 => N10Cert.EC4P3P2.lab
  | .EC4P3P3 => N10Cert.EC4P3P3.lab
  | .EC4P4 => N10Cert.EC4P4.lab
  | .EC4P4P2 => N10Cert.EC4P4P2.lab
  | .EC4P5 => N10Cert.EC4P5.lab
  | .EC4P6 => N10Cert.EC4P6.lab
  | .EC5 => N10Cert.EC5.lab
  | .EC5C4 => N10Cert.EC5C4.lab
  | .EC5P2 => N10Cert.EC5P2.lab
  | .EC5P2P2 => N10Cert.EC5P2P2.lab
  | .EC5P3 => N10Cert.EC5P3.lab
  | .EC5P3P2 => N10Cert.EC5P3P2.lab
  | .EC5P4 => N10Cert.EC5P4.lab
  | .EC5P5 => N10Cert.EC5P5.lab
  | .EC6 => N10Cert.EC6.lab
  | .EC6C4 => N10Cert.EC6C4.lab
  | .EC6P2 => N10Cert.EC6P2.lab
  | .EC6P2P2 => N10Cert.EC6P2P2.lab
  | .EC6P3 => N10Cert.EC6P3.lab
  | .EC6P4 => N10Cert.EC6P4.lab
  | .EC7 => N10Cert.EC7.lab
  | .EC7P2 => N10Cert.EC7P2.lab
  | .EC7P3 => N10Cert.EC7P3.lab
  | .EC8 => N10Cert.EC8.lab
  | .EC8P2 => N10Cert.EC8P2.lab
  | .EC9 => N10Cert.EC9.lab
  | .EP10 => N10Cert.EP10.lab
  | .EP2 => N10Cert.EP2.lab
  | .EP2P2 => N10Cert.EP2P2.lab
  | .EP2P2P2 => N10Cert.EP2P2P2.lab
  | .EP2P2P2P2 => N10Cert.EP2P2P2P2.lab
  | .EP2P2P2P2P2 => N10Cert.EP2P2P2P2P2.lab
  | .EP3 => N10Cert.EP3.lab
  | .EP3P2 => N10Cert.EP3P2.lab
  | .EP3P2P2 => N10Cert.EP3P2P2.lab
  | .EP3P2P2P2 => N10Cert.EP3P2P2P2.lab
  | .EP3P3 => N10Cert.EP3P3.lab
  | .EP3P3P2 => N10Cert.EP3P3P2.lab
  | .EP3P3P2P2 => N10Cert.EP3P3P2P2.lab
  | .EP3P3P3 => N10Cert.EP3P3P3.lab
  | .EP4 => N10Cert.EP4.lab
  | .EP4P2 => N10Cert.EP4P2.lab
  | .EP4P2P2 => N10Cert.EP4P2P2.lab
  | .EP4P2P2P2 => N10Cert.EP4P2P2P2.lab
  | .EP4P3 => N10Cert.EP4P3.lab
  | .EP4P3P2 => N10Cert.EP4P3P2.lab
  | .EP4P3P3 => N10Cert.EP4P3P3.lab
  | .EP4P4 => N10Cert.EP4P4.lab
  | .EP4P4P2 => N10Cert.EP4P4P2.lab
  | .EP5 => N10Cert.EP5.lab
  | .EP5P2 => N10Cert.EP5P2.lab
  | .EP5P2P2 => N10Cert.EP5P2P2.lab
  | .EP5P3 => N10Cert.EP5P3.lab
  | .EP5P3P2 => N10Cert.EP5P3P2.lab
  | .EP5P4 => N10Cert.EP5P4.lab
  | .EP5P5 => N10Cert.EP5P5.lab
  | .EP6 => N10Cert.EP6.lab
  | .EP6P2 => N10Cert.EP6P2.lab
  | .EP6P2P2 => N10Cert.EP6P2P2.lab
  | .EP6P3 => N10Cert.EP6P3.lab
  | .EP6P4 => N10Cert.EP6P4.lab
  | .EP7 => N10Cert.EP7.lab
  | .EP7P2 => N10Cert.EP7P2.lab
  | .EP7P3 => N10Cert.EP7P3.lab
  | .EP8 => N10Cert.EP8.lab
  | .EP8P2 => N10Cert.EP8P2.lab
  | .EP9 => N10Cert.EP9.lab
  | .K13 => N10Cert.K13.lab
  | .P => N10Cert.P.lab
  | .Q => N10Cert.Q.lab
  | .S0 => N10Cert.S0.lab
  | .S1 => N10Cert.S1.lab
  | .S2 => N10Cert.S2.lab
  | .X => N10Cert.X.lab

theorem labels_valid (c : Cell) : labOk c.cert c.lab = true := by
  cases c with
  | EC10 => exact N10Cert.EC10.lab_ok
  | EC4 => exact N10Cert.EC4.lab_ok
  | EC4C4 => exact N10Cert.EC4C4.lab_ok
  | EC4C4P2 => exact N10Cert.EC4C4P2.lab_ok
  | EC4P2 => exact N10Cert.EC4P2.lab_ok
  | EC4P2P2 => exact N10Cert.EC4P2P2.lab_ok
  | EC4P2P2P2 => exact N10Cert.EC4P2P2P2.lab_ok
  | EC4P3 => exact N10Cert.EC4P3.lab_ok
  | EC4P3P2 => exact N10Cert.EC4P3P2.lab_ok
  | EC4P3P3 => exact N10Cert.EC4P3P3.lab_ok
  | EC4P4 => exact N10Cert.EC4P4.lab_ok
  | EC4P4P2 => exact N10Cert.EC4P4P2.lab_ok
  | EC4P5 => exact N10Cert.EC4P5.lab_ok
  | EC4P6 => exact N10Cert.EC4P6.lab_ok
  | EC5 => exact N10Cert.EC5.lab_ok
  | EC5C4 => exact N10Cert.EC5C4.lab_ok
  | EC5P2 => exact N10Cert.EC5P2.lab_ok
  | EC5P2P2 => exact N10Cert.EC5P2P2.lab_ok
  | EC5P3 => exact N10Cert.EC5P3.lab_ok
  | EC5P3P2 => exact N10Cert.EC5P3P2.lab_ok
  | EC5P4 => exact N10Cert.EC5P4.lab_ok
  | EC5P5 => exact N10Cert.EC5P5.lab_ok
  | EC6 => exact N10Cert.EC6.lab_ok
  | EC6C4 => exact N10Cert.EC6C4.lab_ok
  | EC6P2 => exact N10Cert.EC6P2.lab_ok
  | EC6P2P2 => exact N10Cert.EC6P2P2.lab_ok
  | EC6P3 => exact N10Cert.EC6P3.lab_ok
  | EC6P4 => exact N10Cert.EC6P4.lab_ok
  | EC7 => exact N10Cert.EC7.lab_ok
  | EC7P2 => exact N10Cert.EC7P2.lab_ok
  | EC7P3 => exact N10Cert.EC7P3.lab_ok
  | EC8 => exact N10Cert.EC8.lab_ok
  | EC8P2 => exact N10Cert.EC8P2.lab_ok
  | EC9 => exact N10Cert.EC9.lab_ok
  | EP10 => exact N10Cert.EP10.lab_ok
  | EP2 => exact N10Cert.EP2.lab_ok
  | EP2P2 => exact N10Cert.EP2P2.lab_ok
  | EP2P2P2 => exact N10Cert.EP2P2P2.lab_ok
  | EP2P2P2P2 => exact N10Cert.EP2P2P2P2.lab_ok
  | EP2P2P2P2P2 => exact N10Cert.EP2P2P2P2P2.lab_ok
  | EP3 => exact N10Cert.EP3.lab_ok
  | EP3P2 => exact N10Cert.EP3P2.lab_ok
  | EP3P2P2 => exact N10Cert.EP3P2P2.lab_ok
  | EP3P2P2P2 => exact N10Cert.EP3P2P2P2.lab_ok
  | EP3P3 => exact N10Cert.EP3P3.lab_ok
  | EP3P3P2 => exact N10Cert.EP3P3P2.lab_ok
  | EP3P3P2P2 => exact N10Cert.EP3P3P2P2.lab_ok
  | EP3P3P3 => exact N10Cert.EP3P3P3.lab_ok
  | EP4 => exact N10Cert.EP4.lab_ok
  | EP4P2 => exact N10Cert.EP4P2.lab_ok
  | EP4P2P2 => exact N10Cert.EP4P2P2.lab_ok
  | EP4P2P2P2 => exact N10Cert.EP4P2P2P2.lab_ok
  | EP4P3 => exact N10Cert.EP4P3.lab_ok
  | EP4P3P2 => exact N10Cert.EP4P3P2.lab_ok
  | EP4P3P3 => exact N10Cert.EP4P3P3.lab_ok
  | EP4P4 => exact N10Cert.EP4P4.lab_ok
  | EP4P4P2 => exact N10Cert.EP4P4P2.lab_ok
  | EP5 => exact N10Cert.EP5.lab_ok
  | EP5P2 => exact N10Cert.EP5P2.lab_ok
  | EP5P2P2 => exact N10Cert.EP5P2P2.lab_ok
  | EP5P3 => exact N10Cert.EP5P3.lab_ok
  | EP5P3P2 => exact N10Cert.EP5P3P2.lab_ok
  | EP5P4 => exact N10Cert.EP5P4.lab_ok
  | EP5P5 => exact N10Cert.EP5P5.lab_ok
  | EP6 => exact N10Cert.EP6.lab_ok
  | EP6P2 => exact N10Cert.EP6P2.lab_ok
  | EP6P2P2 => exact N10Cert.EP6P2P2.lab_ok
  | EP6P3 => exact N10Cert.EP6P3.lab_ok
  | EP6P4 => exact N10Cert.EP6P4.lab_ok
  | EP7 => exact N10Cert.EP7.lab_ok
  | EP7P2 => exact N10Cert.EP7P2.lab_ok
  | EP7P3 => exact N10Cert.EP7P3.lab_ok
  | EP8 => exact N10Cert.EP8.lab_ok
  | EP8P2 => exact N10Cert.EP8P2.lab_ok
  | EP9 => exact N10Cert.EP9.lab_ok
  | K13 => exact N10Cert.K13.lab_ok
  | P => exact N10Cert.P.lab_ok
  | Q => exact N10Cert.Q.lab_ok
  | S0 => exact N10Cert.S0.lab_ok
  | S1 => exact N10Cert.S1.lab_ok
  | S2 => exact N10Cert.S2.lab_ok
  | X => exact N10Cert.X.lab_ok

def pairMultiplicity (L : Lab) (t : Nat) : Nat :=
  ((List.range 10).map fun i =>
    ((List.range 10).filter fun j => i < j && L.tyc i j == t).length).sum

def patternMultiplicity (L : Lab) (p : Nat) : Nat :=
  ((List.range 10).map fun i => ((List.range 10).map fun j =>
    ((List.range 10).filter fun k => i < j && j < k && L.ptc i j k == p).length).sum).sum

theorem counts_bound (c : Cell) :
    (counts c).orderedTripleSum = tripZ c.cert c.lab ∧
    (counts c).vertexCounts = (List.range c.cert.nc).map (fun r => c.lab.cls.count r) ∧
    (counts c).pairCounts = (List.range c.cert.nt).map (pairMultiplicity c.lab) := by
  cases c <;> decide +kernel

def cappedIntervals (C : Cert) : List (Rat × Rat) :=
  C.ivs.map fun (lo, width) =>
    ((lo : Rat) / C.q0, min ((lo + (width : Rat)) / C.q0) (97 / 200))

theorem common_types_bound (c : Cell) :
    c ∈ nonslab →
    (commonTypes c).map (fun i => commonDomains[i]?.getD (0, 0)) = cappedIntervals c.cert := by
  cases c <;> decide +kernel

theorem exceptional_patterns :
    patternMultiplicity Cell.EP3P2P2.lab 11 = 24 ∧
    patternMultiplicity Cell.EP3P2P2.lab 12 = 6 ∧
    patternMultiplicity Cell.S2.lab 0 = 8 ∧ patternMultiplicity Cell.S2.lab 1 = 56 ∧
    patternMultiplicity Cell.EP2P2P2P2P2.lab 0 = 40 ∧
    patternMultiplicity Cell.EP2P2P2P2P2.lab 1 = 80 := by decide +kernel

end Riesz10S3.CellCert
