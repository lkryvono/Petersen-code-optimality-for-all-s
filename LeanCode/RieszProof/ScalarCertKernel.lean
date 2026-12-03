import Std

namespace Riesz10S3.ScalarCover

structure Box where
  lowerTwo : Rat
  upperTwo : Rat
  lowerOther : Rat
  upperOther : Rat
deriving DecidableEq

/-- Coefficients of `1, z, t, zt, v, zv`, in that order. -/
structure Form where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
  f : Rat
deriving DecidableEq

def term (c lo hi : Rat) := if 0 ≤ c then c * lo else c * hi

def Form.lower (s : Form) (box : Box) (l u : Rat) : Rat :=
  s.a + term s.b l u + term s.c box.lowerTwo box.upperTwo +
    term s.d (l * box.lowerTwo) (u * box.upperTwo) +
    term s.e box.lowerOther box.upperOther +
    term s.f (l * box.lowerOther) (u * box.upperOther)

structure Row where
  lo : Nat
  hi : Nat
  twoLo : Nat
  twoHi : Nat
  otherLo : Nat
  otherHi : Nat
deriving DecidableEq

def scale : Nat := 10000000

def Row.box (r : Row) : Box :=
  ⟨r.twoLo / (scale : Rat), r.twoHi / (scale : Rat),
   r.otherLo / (scale : Rat), r.otherHi / (scale : Rat)⟩

/-- Integer root comparisons, with decreasing second base `a/b`. -/
def Row.roots (r : Row) (N a b : Nat) : Bool :=
  decide (r.twoLo ^ N ≤ 2 ^ r.lo * scale ^ N) &&
  decide (2 ^ r.hi * scale ^ N ≤ r.twoHi ^ N) &&
  decide (r.otherLo ^ N * b ^ r.hi ≤ a ^ r.hi * scale ^ N) &&
  decide (a ^ r.lo * scale ^ N ≤ r.otherHi ^ N * b ^ r.lo)

def Row.signs (r : Row) (N : Nat) (ss : List Form) : Bool :=
  ss.all fun s => decide (0 < s.lower r.box (r.lo / (N : Rat)) (r.hi / (N : Rat)))

def chain (start finish : Nat) : List Row → Bool
  | [] => decide (start = finish)
  | r :: rs => decide (r.lo = start) && chain r.hi finish rs

end Riesz10S3.ScalarCover
