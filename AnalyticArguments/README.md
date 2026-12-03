# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies, in 28 pages: the theorem, the statements that Lean takes from the certificates, the analytic arguments, and a table of their Lean theorems. Evaluations of explicit numerical expressions are omitted. |
| [detailed_proof.pdf](detailed_proof.pdf), [detailed_proof.tex](detailed_proof.tex) | The same proof with all computations (182 pages). |

The proof treats three cases of the exponent: $s=2$, $s>2$ and $-2<s<2$. A statement that the
Lean kernel obtains by a finite computation on a certificate is called a computational statement.

* Section 1 states the theorem and gives the plan of the proof. Section 2 fixes the notation and
  proves the preliminaries: the sums over the pairs of a configuration (the centroid defect, the
  frame defect, the harmonic excess), the two configurations $P$ and $Q$, the criterion for
  congruence, the positive definite kernels, and the divided differences of the Hermite
  interpolation.
* Section 3 treats $s=2$. It states the harmonic theorem and everything that the other two cases
  take from its proof: the linear programming bound, the cap bounds, the cover of the
  configurations by 82 cells, the identity of the certificate of a cell, the margins of the
  80 ordinary cells and the squares that a certificate retains, the bounds in the cells of $P$ and
  $Q$, and the local theorem at the two minimizers. The Lean files are those of
  [LeanCode/S3N10](../LeanCode/S3N10) and [Certificates](../Certificates).
* Sections 4 to 8 treat $s=2p>2$. A minimizer exists, and a minimizer that is not congruent to
  $P$ is a weak competitor: its energy is at most the energy of $P$. Section 5 contains the tools:
  the comparison of the energy with the harmonic energy by a Hermite interpolation at the two
  inner products of $P$, the conformal estimate of the centroid defect and the equation of
  stationarity, the mixed comparison with the seventh power, and the power sums, which $P$
  minimizes for all integer exponents $n\ge 7$. Sections 6 to 8 treat five ranges of $p$: the collar
  $1<p\le 1.005$ (Section 6), the middle range $1.005\le p\le 2.70$ (Section 7), in which the weak
  competitors are excluded on each of the 82 cells from the certificate of the cell, and the shell
  $2.70\le p\le 3.05$, the bridge $3.05\le p\le\frac{15}{4}$ and the tail $p\ge\frac{15}{4}$
  (Section 8). The Lean files are those of [LeanCode/RieszProof](../LeanCode/RieszProof).
* Sections 9 to 12 treat $-2<s<2$. The potential is a positive average of the functions
  $z/(1-az)$, $0<a<1$, of $z=\frac12(1+\langle x_i,x_j\rangle)$, so it suffices to prove the
  inequality for each $a$ (Section 9). Section 10 proves the six moment inequalities, three of
  them by three-point bounds with exact certificates, and uses the harmonic energy as a credit.
  Section 11 treats the four cases of a configuration: a pair with a large inner product, the
  ordinary cells, the cell of $P$ and the cell of $Q$. Section 12 proves the theorem of this case
  and the main theorem. The Lean files are those of
  [LeanCode/Subharmonic](../LeanCode/Subharmonic).
* Section 13 lists the Lean theorems of all statements of the note and what the theorem rests on.

The detailed version adds every numerical step of the proofs and the name of the Lean theorem
after each statement. Its Appendices A to C contain the proof of the harmonic theorem, Appendix D
describes the forms of the certificates and what the Lean kernel checks, and Appendix E lists the
82 cells.
