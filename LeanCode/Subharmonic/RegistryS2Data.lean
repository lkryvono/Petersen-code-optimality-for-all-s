module

public import Certificates.CellS2.Cert

/-! A narrowed S2 witness for the marked MMO triple. The other two
patterns retain the constants and bounds certified in the harmonic proof. -/

@[expose] public section

namespace Subharmonic.RegistryS2

open S3N10

/-- Raising the MMO constant by this many units of the harmonic scale
gives at least the required additional `1/50000` per triple. -/
def increment : Int := 21990233

/-- The original harmonic certificate with just its marked triple constant raised. -/
noncomputable def repriced : Cert :=
  let c := N10Cert.S2.cert
  { c with pats := [{c.pat 0 with cst := (c.pat 0).cst + increment}, c.pat 1, c.pat 2] }

/-- Local coordinates on the second and third original intervals range up to 20/21. -/
def prefixBox (p : CAP.Bernstein.Params) : CAP.Bernstein.Params :=
  { p with w2 := 20, q2 := 21, w3 := 20, q3 := 21 }

def prefixParams : PatP :=
  ⟨17, 400, 272, 267, 155, 30281475278975114729589854592011599872 * 21^34,
   50, 0, 6566248908923951952 * 21^34, 42, 48⟩

end Subharmonic.RegistryS2
