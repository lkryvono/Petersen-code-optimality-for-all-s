module

public import CAP.Interval.Boxes

/-!
# E6, interval arithmetic: the maximum, `e`, the logarithm and the inverse sine (`Init` only)

Four further operations on balls with flags, for the expressions of `CAP/Interval/Expr.lean`.

* `fmax`: the maximum of two balls.
* `eB`: a ball of `e`, from nine decimal digits.
* `flog`: the logarithm of a ball of numbers that are at least `1`. With `u / 2 ^ p ≥ 1` an end of the ball and
  `t = (u - 2 ^ p) / (u + 2 ^ p)`, `log (u / 2 ^ p) = 2 ∑ k, t ^ (2 k + 1) / (2 k + 1)`. `logGo` evaluates the
  partial sum with `N` terms exactly, by Horner's rule with a numerator and a denominator, and the kernel divides
  once; the terms are positive, so that the partial sum at the lower end is a lower bound, and at the upper end
  the tail is at most `2 t ^ (2 N + 1) / ((2 N + 1) (1 - t ^ 2))`.
* `fasin`: the inverse sine of a ball, with a witness `(w, ρ)`: the result is the ball with the midpoint `w` and
  the radius `ρ`, and the flag holds if `0 ≤ w - ρ`, `w + ρ ≤ 3/2`, and the sine of `w - ρ` is at most the lower
  end and the sine of `w + ρ` at least the upper end of the argument. The sine increases on `[0, 3/2]`.

The functions are bit-exact with `certgen/series.py`, which was written first.
-/

@[expose] public section

namespace CAP.Interval

/-- The larger of two natural numbers. -/
noncomputable def natMax (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b)

/-- The maximum of two balls. -/
noncomputable def fmax (x y : Nat × Nat × Bool) : Nat × Nat × Bool := (natMax x.1 y.1, natMax x.2.1 y.2.1, x.2.2 && y.2.2)

/-- A ball of `e`: `2.7182818283 < e < 2.7182818286`. -/
def eB (p B : Nat) : Nat × Nat × Bool :=
  (Nat.add B (Nat.div (Nat.shiftLeft 54365636569 p) 20000000000),
    Nat.add (Nat.div (Nat.shiftLeft 3 p) 20000000000) 2, true)

/-- Horner's rule: the pair `(P, Q)` with `P / Q = ∑ k < c, y ^ k / (2 (off + k) + 1)` for `y = n2 / d2`. -/
noncomputable def logGo (n2 d2 : Nat) : Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat) (fun _ => (0, 1))
    (fun _ ih off =>
      (Nat.add (Nat.mul d2 (ih (Nat.succ off)).2)
          (Nat.mul (Nat.succ (Nat.mul 2 off)) (Nat.mul n2 (ih (Nat.succ off)).1)),
        Nat.mul (Nat.succ (Nat.mul 2 off)) (Nat.mul d2 (ih (Nat.succ off)).2)))

/-- The partial sum with `N` terms of the series of `log (u / 2 ^ p)`, in units of `2 ^ (-p)`, rounded down; `n`
and `d` are `u - 2 ^ p` and `u + 2 ^ p`. -/
noncomputable def logLo2 (p N n d : Nat) : Nat :=
  (fun g => Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul 2 n) g.1) p) (Nat.mul d g.2))
    (logGo (Nat.mul n n) (Nat.mul d d) N 0)

noncomputable def logLo (p N u : Nat) : Nat :=
  logLo2 p N (Nat.sub u (Nat.shiftLeft 1 p)) (Nat.add u (Nat.shiftLeft 1 p))

/-- The bound for the tail of this series, in units of `2 ^ (-p)`, rounded down. -/
def logTail2 (p N n d : Nat) : Nat :=
  Nat.div (Nat.shiftLeft (Nat.mul 2 (Nat.pow n (Nat.succ (Nat.mul 2 N)))) p)
    (Nat.mul (Nat.mul (Nat.succ (Nat.mul 2 N)) (Nat.pow d (Nat.sub (Nat.mul 2 N) 1)))
      (Nat.sub (Nat.mul d d) (Nat.mul n n)))

def logTail (p N u : Nat) : Nat :=
  logTail2 p N (Nat.sub u (Nat.shiftLeft 1 p)) (Nat.add u (Nat.shiftLeft 1 p))

/-- The last part of `flog`: the ball between the bounds `lo` and `hi`. -/
def flog2 (p B N : Nat) (x : Nat × Nat × Bool) (lo hi : Nat) : Nat × Nat × Bool :=
  (Nat.add B (Nat.div (Nat.add lo hi) 2), Nat.sub hi (Nat.div (Nat.add lo hi) 2),
    x.2.2 && Nat.ble (Nat.add (Nat.add B (Nat.shiftLeft 1 p)) x.2.1) x.1 && Nat.ble 1 N)

/-- The logarithm of a ball of numbers that are at least `1`, with `N ≥ 1` terms of the series. -/
noncomputable def flog (p B N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  flog2 p B N x (logLo p N (Nat.sub (Nat.sub x.1 x.2.1) B))
    (Nat.add (Nat.add (logLo p N (Nat.sub (Nat.add x.1 x.2.1) B)) (logTail p N (Nat.sub (Nat.add x.1 x.2.1) B))) 2)

/-- The last part of `fasin`: `s1` and `s2` are the balls of the sines of `w - ρ` and of `w + ρ`. -/
def fasin2 (p B : Nat) (x : Nat × Nat × Bool) (w ρ : Nat) (s1 s2 : Nat × Nat × Bool) : Nat × Nat × Bool :=
  (w, ρ,
    x.2.2 && s1.2.2 && s2.2.2 && Nat.ble B (Nat.sub w ρ) && Nat.ble ρ w &&
      Nat.ble (Nat.mul 2 (Nat.sub (Nat.add w ρ) B)) (Nat.mul 3 (Nat.shiftLeft 1 p)) &&
      Nat.ble (Nat.add s1.1 s1.2.1) (Nat.sub x.1 x.2.1) && Nat.ble x.2.1 x.1 &&
      Nat.ble (Nat.add x.1 x.2.1) (Nat.sub s2.1 s2.2.1) && Nat.ble s2.2.1 s2.1)

/-- The inverse sine of a ball, with the witness `(w, ρ)`. -/
noncomputable def fasin (p B T : Nat) (x : Nat × Nat × Bool) (w ρ : Nat) : Nat × Nat × Bool :=
  fasin2 p B x w ρ (fsinA p B T (Nat.sub w ρ, 0, true)) (fsinA p B T (Nat.add w ρ, 0, true))

end CAP.Interval
