module

public import CAP.Interval.Series

/-!
# E6, interval arithmetic: the exponential function of a ball (`Init` only)

**Statement.** If `t` lies in a ball whose midpoint is not negative and which lies above `-1`, then `exp (-t)`
lies in the ball that `expnB` returns.

**The partial sum is exact.** `horGo k` is Horner's rule with natural numbers for a series with the denominators
`k 0, k 1, …`, the recursion of `serGo`: with the triple `(P, Q, D)` for the number `(P - Q) / D`,

  `h ↦ 1 - y / (s (k i)) * h`,  `(P, Q, D) ↦ (s (k i) D + y Q, y P, s (k i) D)`.

For `k i = i + 1`, `s = 2 ^ p` and `y = μ 2 ^ p` it yields the partial sum of `∑ i, (-μ) ^ i / i!` with `N + 1`
terms at the midpoint `μ`, without rounding and without the cancellation that this series has in floating
point. The radius of the result is `3 r` for the radius `r` of the argument (the function has the Lipschitz
constant `3` above `-1`), twice the first omitted term, and `3` for the two quotients. The first omitted term
bounds half of the tail if `2 μ ≤ N + 2`, which is a test.

`exp a` for `a ≥ 0` is the reciprocal of `exp (-a)`; the expressions of `CAP/Interval/Expr.lean` have `exp (-a)`
as a constructor.

The functions are bit-exact with `certgen/series.py` (`hor_go`, `expn_b`, `fexpn_a`), which was written first.
-/

@[expose] public section

namespace CAP.Interval

/-- Horner's rule with natural numbers for a series with the denominators `k off, k (off + 1), …`: the triple
`(P, Q, D)` after `c` steps. -/
noncomputable def horGo (k : Nat → Nat) (s y : Nat) : Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat × Nat) (fun _ => (1, 0, 1))
    (fun _ ih off =>
      (Nat.add (Nat.mul (Nat.mul s (k off)) (ih (Nat.succ off)).2.2) (Nat.mul y (ih (Nat.succ off)).2.1),
        Nat.mul y (ih (Nat.succ off)).1,
        Nat.mul (Nat.mul s (k off)) (ih (Nat.succ off)).2.2))

/-- The last part of `expnB`: `y` is the midpoint in units of `2 ^ (-p)`, `s = 2 ^ p`, and `g` is the triple of the
partial sum. -/
noncomputable def expnB3 (p B N b r y s : Nat) (g : Nat × Nat × Nat) : Nat × Nat × Bool :=
  (Nat.sub (Nat.add B (Nat.div (Nat.shiftLeft g.1 p) g.2.2)) (Nat.div (Nat.shiftLeft g.2.1 p) g.2.2),
    Nat.add (Nat.add (Nat.mul 3 r)
      (Nat.div (Nat.shiftLeft (Nat.mul 2 (Nat.pow y (Nat.succ N))) p) (Nat.mul (Nat.mul g.2.2 s) (Nat.succ N)))) 3,
    Nat.ble (Nat.div (Nat.shiftLeft g.2.1 p) g.2.2) (Nat.add B (Nat.div (Nat.shiftLeft g.1 p) g.2.2)) &&
      Nat.ble (Nat.mul 2 y) (Nat.mul s (Nat.add N 2)) && Nat.ble B b && Nat.ble r (Nat.add y s))

/-- The second part of `expnB`. A value that several places use is an argument: the kernel computes it once. -/
noncomputable def expnB2 (p B N b r y s : Nat) : Nat × Nat × Bool :=
  expnB3 p B N b r y s (horGo Nat.succ s y N 0)

/-- The ball of `exp (-t)` for `t` in the ball `(b, r)`: the partial sum with `N + 1` terms at the midpoint. The
flag holds if the midpoint of the argument is at least `0`, if `r ≤ μ 2 ^ p + 2 ^ p` for the midpoint `μ`, and
if `2 μ ≤ N + 2`. -/
noncomputable def expnB (p B N b r : Nat) : Nat × Nat × Bool :=
  expnB2 p B N b r (Nat.sub b B) (Nat.shiftLeft 1 p)

/-- The same for a ball with a flag. -/
noncomputable def fexpn (p B N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  withFlag (expnB p B N x.1 x.2.1) x.2.2

/-- `exp (-t)` of a ball, with `N = 3 (⌊μ⌋ + 1) + p / 2 + 8` for the midpoint `μ` of the ball. -/
noncomputable def fexpnA (p B : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  fexpn p B (Nat.add (Nat.add (Nat.mul 3 (Nat.succ (Nat.shiftRight (Nat.sub x.1 B) p))) (Nat.shiftRight p 1)) 8) x

end CAP.Interval
