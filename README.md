# The minimal Riesz energies of 10 points on S³

This repository contains a Lean 4 formalization of the solution to the minimization problem of the
Riesz $s$-energy of $N=10$ points on the sphere $S^3$, for every real exponent $s>-2$. The main
theorem says that, up to orthogonal transformations and relabelling of the points, the energy has
exactly one minimizer for every exponent $s\neq 2$: two regular pentagons on two orthogonal great
circles for $-2<s<2$, and the Petersen code for $s>2$. At the harmonic exponent $s=2$ it has
exactly these two minimizers.

| Exponent | Minimizers, up to orthogonal transformations and relabelling | Minimal energy |
| --- | --- | --- |
| $-2<s<2$ | the two orthogonal pentagons $Q$ | $m_Q(s)$ |
| $s=2$ | the Petersen code $P$ and the two orthogonal pentagons $Q$ | $\frac{45}{2}$ |
| $s>2$ | the Petersen code $P$ | $m_P(s)$ |

## Preliminaries

The *signed Riesz energy* with the exponent $s$ of a configuration $Y=(y_1,\ldots,y_{10})$ of ten
points on the unit sphere $S^3\subset\mathbb{R}^4$ is

```math
E_s(Y)=\sum_{1\le i\lt j\le 10}\phi_s\bigl(\lVert y_i-y_j\rVert\bigr),\qquad
\phi_s(r)=\begin{cases}-r^{-s}, & s\lt 0,\\ -\log r, & s=0,\\ r^{-s}, & s\gt 0.\end{cases}
```

For $s>0$ it is the Riesz energy, and for $s=2$ the harmonic energy, the electrostatic energy of
unit charges in $\mathbb{R}^4$. For $s=0$ it is the logarithmic energy. For $s<0$ a configuration
minimizes $E_s$ if and only if it maximizes the sum of the powers
$\lVert y_i-y_j\rVert^{\lvert s\rvert}$ of its distances. A configuration is *admissible* for $s$
if $s<0$ or its ten points are distinct: points may coincide only for negative exponents.

In what follows, $P$ and $Q$ are the following two configurations.

**The Petersen code $P$.** Let $v_0,\ldots,v_4$ be the vertices of a regular simplex in
$\mathbb{R}^4$ with centre $0$. The configuration $P$ consists of the ten points

```math
\frac{v_i+v_j}{\lVert v_i+v_j\rVert},\qquad 0\le i\lt j\le 4,
```

one point in the direction of the midpoint of every edge of the simplex. Two points of $P$ have
the inner product $-\frac23$ if their edges have no common vertex, and $\frac16$ otherwise. The
15 pairs with the inner product $-\frac23$ are the edges of the Petersen graph.

**Two orthogonal pentagons $Q$.** The configuration $Q$ consists of the ten points

```math
\Bigl(\cos\tfrac{2\pi k}{5},\ \sin\tfrac{2\pi k}{5},\ 0,\ 0\Bigr)\quad\text{and}\quad
\Bigl(0,\ 0,\ \cos\tfrac{2\pi k}{5},\ \sin\tfrac{2\pi k}{5}\Bigr),\qquad k=0,\ldots,4:
```

a regular pentagon on a great circle, and a regular pentagon on the great circle of the
orthogonal plane.

Their energies are $E_s(Q)=m_Q(s)$ for every $s$ and $E_s(P)=m_P(s)$ for $s>0$, where

```math
m_Q(s)=10\,\phi_s\bigl(\sqrt{a}\bigr)+25\,\phi_s\bigl(\sqrt{2}\bigr)+10\,\phi_s\bigl(\sqrt{b}\bigr),
\quad a=\tfrac{5-\sqrt5}{2},\ \ b=\tfrac{5+\sqrt5}{2},
\qquad
m_P(s)=15\,\bigl(\tfrac{10}{3}\bigr)^{-s/2}+30\,\bigl(\tfrac{5}{3}\bigr)^{-s/2}.
```

For example $m_Q(0)=-5\log 5-\frac{25}{2}\log 2$, and $m_Q(2)=m_P(2)=\frac{45}{2}$.

## Formalized theorem

**Theorem.** Let $s>-2$ be a real number, and let $m(s)=m_Q(s)$ for $s<2$, $m(2)=\frac{45}{2}$,
and $m(s)=m_P(s)$ for $s>2$. The configurations $P$ and $Q$ from above have the following
properties:

1. $P$ and $Q$ are admissible for $s$, and $P$ does not arise from $Q$ by an orthogonal
   transformation and a relabelling of the points.
2. Every configuration $Y$ of 10 points on $S^3$ that is admissible for $s$ satisfies
   $E_s(Y)\ge m(s)$.
3. Equality $E_s(Y)=m(s)$ holds if and only if $s\ge 2$ and $Y$ arises from $P$, or $s\le 2$ and
   $Y$ arises from $Q$, by an orthogonal transformation and a relabelling of the points.

`PetersenRiesz.riesz_minimizers` is the Lean formulation of this theorem. The following
declaration is from [Showcase.lean](Showcase.lean), which contains all definitions that the
statement uses and imports only Mathlib.

```lean
theorem riesz_minimizers (s : ℝ) (hs : -2 < s) :
    Admissible s P ∧ Admissible s Q ∧ ¬ Congruent P Q ∧
    ∀ X : Cloud, Admissible s X →
      minimumValue s ≤ energy s X ∧
        (energy s X = minimumValue s ↔
          (2 ≤ s ∧ Congruent X P) ∨ (s ≤ 2 ∧ Congruent X Q))
```

<table><tr><td>

**Dependencies:** The proof of `PetersenRiesz.riesz_minimizers` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms; the file tests this. No file of
the proof uses `sorry`, `native_decide` or an additional axiom.

</td></tr></table>

## The proof

[AnalyticArguments/analytic_arguments.pdf](AnalyticArguments/analytic_arguments.pdf) contains the
proof in the form that Lean verifies: the theorem, the statements that Lean takes from finite
certificates, and the analytic arguments that lead from these statements to the theorem, with a
table of their Lean theorems. The proof has three parts.

* **$s=2$.** The harmonic theorem of
  [Harmonic-Energy-10-Points-S3](https://github.com/lukasliehr/Harmonic-Energy-10-Points-S3):
  a cover of the configurations by 82 cells, certificates of a three-point bound on 80 of them,
  and a local theorem at the two minimizers.
* **$s>2$.** A Hermite interpolation at the two inner products of $P$ compares the energy with
  the harmonic energy; a conformal estimate controls the centroid; the remaining inequality is
  proved on each cell of the harmonic proof from the certificate of the cell.
* **$-2<s<2$.** The potential is a positive average of the functions $z/(1-az)$, $0<a<1$, of
  $z=\frac12(1+\langle y_i,y_j\rangle)$; an interpolation at the three inner products of $Q$,
  six moment inequalities (three of them three-point bounds), and the harmonic energy as a credit
  prove the inequality for each $a$.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The proof is
  `PetersenRiesz.Verified.riesz_minimizers`, which joins the theorems of the three cases of the
  exponent below; Lean checks there that the definitions of the file unfold to those of the
  proof.
- [LeanCode/Subharmonic/Main.lean](LeanCode/Subharmonic/Main.lean): the case $-2<s<2$,
  `Subharmonic.pentagons_minimize`.
- [LeanCode/RieszProof/Superharmonic.lean](LeanCode/RieszProof/Superharmonic.lean): the cases
  $s=2$ and $s>2$, `Riesz10S3.riesz_minimizers`.
- [LeanCode/RieszProof/Endpoint.lean](LeanCode/RieszProof/Endpoint.lean): the case $s=2$ in the
  notation of the proof, `Riesz10S3.harmonic_endpoint`.
- [LeanCode/S3N10/HarmonicTheorem.lean](LeanCode/S3N10/HarmonicTheorem.lean): the harmonic theorem
  `Harmonic10S3.harmonic_energy_10_points_S3`, and
  [Certificates/Theorem/Harmonic10.lean](Certificates/Theorem/Harmonic10.lean), which derives it
  from the certificates of the cells.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF). |
| [LeanCode/RieszProof](LeanCode/RieszProof) | The cases $s=2$ and $s>2$: 2,197 Lean modules, the analytic arguments, the checkers of the scalar inequalities and their certificates. |
| [LeanCode/Subharmonic](LeanCode/Subharmonic) | The case $-2<s<2$: 109 Lean modules, the analytic arguments and the certificates of the moment inequalities and of the cells. |
| [LeanCode/S3N10](LeanCode/S3N10) | The harmonic theorem: statement, checker of the cells, soundness theorems, analytic part. |
| [LeanCode/CAP](LeanCode/CAP), [LeanCode/N14](LeanCode/N14), [LeanCode/CAPNumeral.lean](LeanCode/CAPNumeral.lean) | The general library of the checkers: packed numbers, Bernstein arrays, trees of bisections, three-point bounds, positive definiteness. |
| [LeanCode/PowerLift.lean](LeanCode/PowerLift.lean), [LeanCode/MatrixChecks.lean](LeanCode/MatrixChecks.lean) | The power sums at the Petersen code. |
| [Certificates](Certificates) | The certificates of the harmonic theorem: 2,006 Lean modules with exact data, the kernel checks and the statements that follow from them. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, install [elan](https://github.com/leanprover/elan) and run

```sh
lake exe cache get
lake build
```

in the root of the repository. `Showcase.lean` produces one expected `sorry` warning. A complete
build compiles the 4,394 Lean files of this repository
on top of Mathlib. The largest imports open thousands of certificate files. On a Linux machine
with limited memory or file handles, use the following in place of the second command to compile
one module at a time.

```sh
ulimit -Sn "$(ulimit -Hn)"
LEAN_NUM_THREADS=1 lake build
```

To typeset the proof, run `pdflatex analytic_arguments.tex` in
[AnalyticArguments](AnalyticArguments) until the cross-references are stable.

## Sources

The harmonic theorem, its certificates and the general checkers come from the following pinned
sources.

- [Harmonic-Energy-10-Points-S3 at ecf1d5e](https://github.com/lukasliehr/Harmonic-Energy-10-Points-S3/tree/ecf1d5ecae6104e482112485d1250378adc60efa)
- [Lean4CAP at 55eb29a](https://github.com/lukasliehr/Lean4CAP/tree/55eb29ad7841d38b115372d3ecf1859b8587a49f)
