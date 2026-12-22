# Proof guide for Fair PCA in Lean 4

## What Lean proves

For rational symmetric $C,B_1,\ldots,B_k$, consider

$$
f(P)=\mathrm{tr}(CP)+\min_{1\le j\le s} g_j\big((\mathrm{tr}(B_iP))_{i=1}^k\big).
$$

The output specification in [Theorem.lean](FairPCA/Theorem.lean) requires a **rational** matrix $Q$ satisfying

$$
Q^\top=Q,\quad Q^2=Q,\quad \mathrm{tr}(Q)=\mathrm{rank}(Q)=d,\quad
0\le\max_{P\in\mathrm{Gr}(d,n)} f(P)-f(Q)\le 2^{-t}.
$$

Lean checks rank over both $\mathbb Q$ and $\mathbb R$. The maximum ranges over all real orthogonal projectors. Let $N=n+s+\ell+L+t+2$, with $s$ counting the pieces. For each fixed $k$, the exponent in a polynomial bound is chosen **before** the instance.

| Lean result | Guarantee |
| --- | --- |
| [`Complexity.theorem1`](FairPCA/PaperTheorem.lean) | For each fixed $k$, one machine and exponent $j$ work for every valid input. The machine writes the entire rational matrix in at most $N^j$ transitions. |
| [`Complexity.theorem1_length`](FairPCA/PaperTheorem.lean) | The same guarantee measured in the bit length of the actual input word. |
| [`Complexity.fairPCA_time`](FairPCA/PaperTheorem.lean) | With $g=k+1$ groups and $f(P)=\min_i\mathrm{tr}(B_iP)$, the bound is $(n+L+t+2)^{j_g}$. |
| [`Complexity.fairPCA_explicit`](FairPCA/PaperTheorem.lean) | The comparison is stated directly against all real symmetric idempotent matrices of rank $d$. |
| [`Grid.fixed_dimensional_feasibility`](FairPCA/GridComplete.lean) | For every fixed variable cap $R$, one transducer decides a conjunction of rational polynomial sign tests on real points in polynomial time in its grid word length. |
| [`Critical.pattern_count`](FairPCA/PatternBound.lean) | At most $(4md+4r+1)^r$ sign patterns occur for $m$ real polynomials of total degree at most $d$ on $\mathbb R^r$, including zero signs. |

[A two-group example](examples/TwoGroups.lean) checks a nontrivial input for every precision. Take $n=2$, $d=1$, $B_1=\mathrm{diag}(1,0)$ and $B_2=\mathrm{diag}(0,1)$. The projector with all entries equal to $1/2$ gives both groups $1/2$. Applying the machine theorem yields $Q_{11},Q_{22}\ge 1/2-2^{-t}$ with exact rank one.

**Scope.** These are existence theorems for deterministic finite machines on well-formed inputs. The time bound includes writing the output. The project does not extract an executable implementation of the polynomial-time machine, give a practical exponent, or solve exact threshold decision for the Fair PCA optimum. The separate executable [reference search](FairPCA/Theorem.lean) is exhaustive.

**Encoding.** In [`Size`](FairPCA/FixedK.lean), the field `s` is one less than the number of pieces. [`InputBounds`](FairPCA/InputBits.lean) requires distinct exponent vectors within each list. Each exponent is bounded by $\ell$, which follows from the paper's total degree assumption. Numerator magnitudes and positive denominators have at most $L$ bits. [`Header`](FairPCA/Header.lean) uses binary reduced rationals with self-delimiting lengths, unary structural parameters and unary monomial exponents. In particular, the time parameter counts the **numerical** degree $\ell$ and precision $t$. The [header length](FairPCA/TapeEndpoints.lean) lies between $N$ and a fixed power of $N$. The group encoding supplies the zero linear term and fixed coordinate polynomials as part of the same format.

## Why a near-optimal spectral witness exists

The proof needs a witness close to the optimum. It suffices to prove the second-order conditions for a smooth auxiliary problem.

1. Perturb the matrices using a dyadic step. On every projector, $|\widetilde f-f|\le 2^{-t}/16$. Let $Z$ maximize $\widetilde f$, set $z=\widetilde y(Z)$ and write $g=\min_j g_j$.
2. Let $2^b$ bound the Lipschitz constant of $g$ on the measurement box. Set $T=2^{2b+t+4}$ and maximize

   ```math
   F(P)=\mathrm{tr}(\widetilde C P)-T\lVert\widetilde y(P)-z\rVert_2^2.
   ```

   For a maximizer $P$ and $r=\lVert\widetilde y(P)-z\rVert_2$, comparison with $Z$ gives

   ```math
   \widetilde f(Z)-\widetilde f(P)\le 2^b r-Tr^2\le 2^{-t}/16.
   ```

3. Along $e^{sK}Pe^{-sK}$ with $K^\top=-K$, the first variation gives the pencil with $w=-2T(\widetilde y(P)-z)$. On the kernel of the $k$ measurement derivatives the extra quadratic term in the second variation vanishes. The resulting sign condition bounds the number of inversions by $k$.
4. The auxiliary function $\min\lbrace \widetilde f(\cdot),\widetilde f(P)\rbrace$ has $P$ as an exact maximizer and stays within $2^{-t}/8$ of $f$. The algorithm never needs $Z$, $z$ or this auxiliary function.

See [Penalty](FairPCA/Penalty.lean), [PenaltyBounds](FairPCA/PenaltyBounds.lean), [Quadratic](FairPCA/Quadratic.lean), [Rotation](FairPCA/Rotation.lean) and [Inversions](FairPCA/Inversions.lean). This argument suffices for additive approximation. It leaves the stronger assertion about arbitrary local maximizers of the nonsmooth objective outside the proof. The older [`theorem1_spectral`](FairPCA/Main.lean) and [`Problem.correct`](FairPCA/Quantitative.lean) retain intermediate hypotheses. Start with [`correct_of_systems`](FairPCA/Compile.lean) for the stronger result.

## How the bit bounds fit together

**Perturbation and spectral window.** [MinorSearch](FairPCA/MinorSearch.lean) checks at most $1+(n-k-1)_+\binom n{k+1}$ exponents using integer determinants. [MinorWork](FairPCA/MinorWork.lean) bounds the scalar schedule and certificate lengths. A lower bound on a shifted principal minor implies that any closed interval of length $2^{-b'}$ contains at most $k+1$ eigenvalues, counted with multiplicity. The exponent $b'$ is polynomially bounded. Repeated eigenvalues are allowed. See [QuantGap](FairPCA/QuantGap.lean), [QuantBox](FairPCA/QuantBox.lean) and [FixedK](FairPCA/FixedK.lean).

**Fixed-dimensional systems.** If $a+b\le k+1$ columns are removed or added, one chart has

$$
k+1+(a+b)(\min(n,k+1)+1)\le(k+1)(k+3)
$$

real variables. [Charts](FairPCA/Charts.lean) proves an exact bijection. [ClearTests](FairPCA/ClearTests.lean) checks positivity before clearing the variable denominators. [Compile](FairPCA/Compile.lean) proves exact equivalence to finite lists of rational polynomial equalities, strict inequalities and weak inequalities. [SystemDegree](FairPCA/SystemDegree.lean) bounds their degrees, support sizes and counts for every chart.

**Expanded coefficients.** [Height](FairPCA/Height.lean) bounds the sum of absolute coefficient values by $2^w$ and makes all reduced denominators divide $D^w$. For $0<D\le 2^L$, each coefficient then needs at most $(L+1)w+1$ bits per numerator magnitude and denominator. [Literals](FairPCA/Literals.lean) supplies a common $D$ for the inputs, dyadic perturbation, rational filter and adaptive thresholds. [SystemHeight](FairPCA/SystemHeight.lean) propagates the bound through determinants, adjugates and polynomial substitution. [SystemCode](FairPCA/SystemCode.lean) and [Batch](FairPCA/Batch.lean) prove unique parsing and polynomial length of the complete disjunction on every reachable history, including histories of incorrect replies.

**Recovery.** [FastRecovery](FairPCA/FastRecovery.lean) requests additional precision for [VolumeSearch](FairPCA/VolumeSearch.lean). Each successful exchange more than doubles the absolute determinant. With $V$ the selected columns of the integer table, the answer is

$$
Q=\frac{V\mathrm{adj}(V^\top V)V^\top}{\det(V^\top V)}.
$$

[RecoveryCost](FairPCA/RecoveryCost.lean) bounds operation counts and operand sizes. [ArithmeticBits](FairPCA/ArithmeticBits.lean) verifies signed binary arithmetic, including exact division by a positive integer. [ArithmeticCharge](FairPCA/ArithmeticCharge.lean) bounds the bit-cell charge of valid instruction lists fitting the schedule, with free wiring. The [tape implementation](FairPCA/TapeProjectRecover.lean) also pays for generating and scanning candidates, indexing the data, normalizing rationals, and writing the output.

## The verified reduction on binary tapes

The key definition [`Uniform.Fast c f`](FairPCA/Machine/UniformPoly.lean) means

$$
\exists M,j\quad \forall a,\qquad
M(c.\mathrm{input}(a))\text{ writes } f(a)
\text{ within }c.\mathrm{size}(a)^j\text{ steps}.
$$

The parameter $c.\mathrm{size}$ is used in the proof. The machine receives only the input bits. A proof of existence need not produce an efficient executable Lean program.

1. [Preparation](FairPCA/TapeRadius.lean) parses the header and computes the exact radius and loop count. [Perturbation](FairPCA/TapeExponent.lean) computes the chosen exponent, scales, and filter indices.
2. [Reply decoding](FairPCA/ReplyFormula.lean) appends a single one to the known bisection digits, followed by zeros. This places the next midpoint in the unfinished coordinate. For a finished coordinate it leaves the lower endpoint unchanged. [TapeReply](FairPCA/TapeReply.lean) reads the bits from the actual stack frames. Both proofs hold for arbitrary reply histories.
3. [Chart enumeration](FairPCA/TapeCharts.lean) visits the finite coordinate choices. [QueryData.assemble](FairPCA/TapeAssemble.lean) constructs each chart's complete sign system in a precisely specified format. The [pencil and box](FairPCA/TapeBox.lean), [filter](FairPCA/SampleFilter.lean), [correction columns](FairPCA/TapeColumnsClear.lean), and [objective](FairPCA/TapeObjective.lean) are evaluated by rational programs. The proofs include grid points where a Gram matrix is singular.
4. [GridTime](FairPCA/GridTime.lean) composes these programs with the [verified sign solver](FairPCA/GridComplete.lean). Its running time is charged in its **own** input length. [TapeFinish](FairPCA/TapeFinish.lean) recovers the projector using integer determinant comparisons. [TapeEndpoints](FairPCA/TapeEndpoints.lean) handles $d=0$ and $d=n$ directly, including dimension zero. [Multitape](FairPCA/Machine/Multitape.lean) verifies the final simulation.

For a dimension cap $R$, [`Grid.input`](FairPCA/TapeGrid.lean) records the actual dimension $r$, number of atoms $m$, and degree bound $d$ in unary. The table gives the relation tags and reduced rational values on $\lbrace 0,\ldots,d\rbrace^R$, using the first $r$ coordinates. Padding repeats rows when $r<R$. There are $(d+1)^R$ rows. [`Grid.samples_inj`](FairPCA/TapeGrid.lean) proves uniqueness using Schwartz–Zippel. The unknowns still range over **all real numbers**. The grid represents polynomials exactly, so checking feasible grid points alone would be insufficient. For example, $x^2=2$ has no integer solution.

The earlier [sparse reduction](FairPCA/DecisionTime.lean) remains available. Its `DataMachines` contract asks for canonically ordered sparse monomials. The final proof constructs the evaluation table directly and avoids requiring that sparse assembly program. No general conversion from the new format to the old one is assumed.

## Fixed-dimensional real feasibility

For one variable, [Sample](FairPCA/Sample.lean) multiplies the nonzero constraint polynomials, adds guard roots on either side of every real root, then samples the roots of the resulting polynomial and its derivative. [SampleAll](FairPCA/SampleAll.lean) checks that every sign pattern occurs at a sample point. There are at most $D=2md+3$ distinct sample points, including for empty lists, constant tests, and repeated roots.

[Hermite](FairPCA/Hermite.lean) proves the signature identity

$$
\mathrm{sig}(H(f,q))=\sum_{x\in\mathbb R, f(x)=0}\mathrm{sign}(q(x))
$$

for nonzero $f$, counting distinct roots. [SignCompute](FairPCA/SignCompute.lean) recovers the occurring patterns with at most $1+3Dm$ moment queries. [HermiteMachine](FairPCA/HermiteMachine.lean), [SampleTime](FairPCA/SampleTime.lean), [SignTape](FairPCA/SignTape.lean) and [SampleGridDecision](FairPCA/SampleGridDecision.lean) verify bit time for the matrix, its signature, adaptive row selection, and the full decision on the grid word.

For multiple variables the [critical-point argument](FairPCA/CriticalCells.lean) perturbs a product of constraints that vanishes at the boundaries of sign cells. The maximum in each strict cell satisfies $x_i^D=G_i(x)$ with $\deg G_i<D$. [CriticalCount](FairPCA/CriticalCount.lean) reduces monomials modulo these equations and uses interpolation to bound the number of solutions by $D^r$. [CriticalShift](FairPCA/CriticalShift.lean) handles zero signs via two small shifts. [PatternBound](FairPCA/PatternBound.lean) yields the count in the table above. For a fixed number of variables, extending the patterns of the shorter family by the three possible signs therefore costs only polynomially many candidate rows. The same [signature queries](FairPCA/SignGlobal.lean) work across all values of the remaining real variables.

### Why the projection works even when leading coefficients vanish

[ProjectionComplete](FairPCA/ProjectionComplete.lean) supplies the projection required by [SignProjection](FairPCA/SignProjection.lean). For $m$ tests of degree at most $d$, fix all coordinates except $t$ and write $f_i(t)$ for the resulting univariate polynomials. Some may be identically zero. Use one extra **formal** indeterminate $U$ and set

$$
H(U,t)=\prod_{i=1}^{m}(U+f_i(t)),\qquad
z=|\lbrace i:f_i\equiv0\rbrace|.
$$

The first nonzero coefficient of $H$ in $U$ is

$$
[U^z]H=\prod_{i:f_i\not\equiv0} f_i(t).
$$

This includes the empty product. The [coefficient identity](FairPCA/ProjectionProduct.lean) and [specialization proof](FairPCA/ProjectionAuxiliary.lean) show that $(m+1)(md+1)$ rational polynomial signs of degree at most $md$ recover $z$ and the actual degree $a$ of that product. For example, with $f_1=at$ and $f_2=t-1$ the constant coefficient is $at(t-1)$ if $a\ne0$. When $a=0$, the first nonzero coefficient is $t-1$ at index one. [Three short Lean examples](examples/DegreeDrop.lean) also cover the case where both factors vanish.

The earlier [width proof](FairPCA/ProjectionAuxWidth.lean) used a representative point for each realizable sign vector. The current [decoder](FairPCA/Eliminate.lean) reads a list of signs directly. For each of the $(m+1)(md+1)$ pairs $(z,a)$, with $a$ the degree of the nonzero product, the sampler has degree $n_H=2a+3$ on its branch. If $c$ is the leading coefficient there, the [cleared sampler](FairPCA/MarkedFormula.lean) is $c^8$ times the original sampler. It has exactly the same roots. Its formula can also be evaluated wherever that branch is invalid.

The [Hermite calculation](FairPCA/LiftAlgebra.lean) uses Cramer's rule. If $D$ is the common denominator of the entries and $H$ the Hermite matrix, the polynomial matrix used for sign tests is $D^2H$. On the selected branch $D\ne0$, so its signature is unchanged. On the other branches the tests still have well-defined polynomial values. The [decoder](FairPCA/LiftDecode.lean) recovers the signature from the coefficient signs of **one** characteristic polynomial. Substitution of $-X$ just reverses the signs of odd-index coefficients.

The [index set](FairPCA/Eliminate.lean) therefore contains

$$
(m+1)(md+1)\bigl(1+R(2md+4)\bigr)
$$

entries for $R$ common signature queries, including padding. [MarkedPick](FairPCA/MarkedPick.lean) selects the unique correct pair. [EliminateTape](FairPCA/EliminateTape.lean) charges for the table construction and decoding, including the work done on all other pairs.

### How the bit-time proof closes

1. **Initial access.** [LiftGrid](FairPCA/LiftGrid.lean) interpolates one variable at a time. From the input table it computes the value of each polynomial at arbitrary rational arguments in polynomial bit time for a fixed dimension cap. [RecReads](FairPCA/RecReads.lean) reads the relation tags and handles padding.
2. **Degree and evaluation.** [`Rapid`](FairPCA/Rapid.lean) pairs a polynomial degree bound with a proof that the machine can compute exact rational values on any uniformly accessible input tuple. [RapidFamily](FairPCA/RapidFamily.lean) uses one exponent for all indices of a table. [MarkedInterpolation](FairPCA/MarkedInterpolation.lean) and [MarkedTime](FairPCA/MarkedTime.lean) establish these properties for the candidate products, sampler and query.
3. **Matrix size and bit cost.** Suppose $b$ bounds the total degrees of the coefficients of both polynomials in the trailing variables. For matrix order $n_H$ and padded division parameter $l$, [LiftDegree](FairPCA/LiftDegree.lean) bounds each projected characteristic coefficient's degree by

   ```math
   n_H\bigl(2b(n_H+l)+(n_H+l)b+b\bigr).
   ```

   [LiftTape](FairPCA/LiftTape.lean) and [LiftRapid](FairPCA/LiftRapid.lean) implement the actual determinant and coefficient calculations. The recursion evaluates these polynomials on demand. It never needs a full expansion of the multivariate coefficients. The [time-to-length bound](FairPCA/Machine/UniformPoly.lean) controls the binary values produced by the transducers.
4. **Uniform recursion.** [RecSlice](FairPCA/RecSlice.lean) bounds every intermediate list of distinct sign patterns using the pattern count. [RecLoop](FairPCA/RecLoop.lean) compiles a single step on all valid intermediate states. [RecStep](FairPCA/RecStep.lean) uses one enumeration in one fewer variable, then [merges the decoded fibers](FairPCA/RecMerge.lean). [RecEnumerate](FairPCA/RecEnumerate.lean) iterates over the tests and inducts on the fixed dimension. [RecSolver](FairPCA/RecSolver.lean) handles every dimension up to the cap with a single machine. No real sample coordinate is part of the machine input.
5. **Composition.** [GridComplete](FairPCA/GridComplete.lean) proves `Nonempty (Grid.Solver R)` for every $R$. [PaperTheorem](FairPCA/PaperTheorem.lean) instantiates $R=(k+1)(k+3)$ for $k$ measurements, or $R=(g+1)(g+3)$ for $g$ groups. The theorem parameters are now just the fixed count and the ordinary mathematical input assumptions.

The modules in [Machine](FairPCA/Machine) adapt the tape, arithmetic and determinant infrastructure from SmoothedSDPLean. All these modules are included here. See the [README](README.md) for build and verification instructions.
