# Fair PCA in Lean 4

This repository formalizes **Theorem 1** of Tianyun Tang’s *Fair PCA is polynomial-time solvable*, including the polynomial bit complexity bound.

For a fixed number of groups $k$, let $B_1,\ldots,B_k$ be rational symmetric matrices of order $n$. Define

$$
f(P)=\min_{1\le i\le k}\operatorname{tr}(B_i P).
$$

For every $0\le d\le n$ and precision $t$, the algorithm returns a rational matrix $Q$ with

$$
Q^\top=Q,\qquad Q^2=Q,\qquad \operatorname{rank}(Q)=d,
\qquad f(Q)\ge \max_{P\in\mathrm{Gr}(d,n)} f(P)-2^{-t},
$$

where $\mathrm{Gr}(d,n)$ denotes the real orthogonal projectors of rank $d$.
If $L$ bounds the bit lengths of the entries, the running time is $(n+L+t+2)^{O_k(1)}$ bit operations. The same deterministic multitape machine and exponent work for every input with that fixed group count.

## Where to start

| Result | Lean statement |
| --- | --- |
| Theorem 1 for the more general polynomial objective | [`theorem1`](FairPCA/PaperTheorem.lean#L16) |
| Time bound in terms of the encoded input length | [`theorem1_length`](FairPCA/PaperTheorem.lean#L26) |
| Fair PCA with the rank, approximation and time guarantees written out | [`fairPCA_explicit`](FairPCA/PaperTheorem.lean#L67) |
| Polynomial-time feasibility of real polynomial systems in fixed dimension | [`fixed_dimensional_feasibility`](FairPCA/GridComplete.lean#L26) |

The [two-group example](examples/TwoGroups.lean) illustrates the guarantee when the groups favor different coordinate axes. The [proof guide](PROOF.md) explains the spectral argument, the reduction to a fixed number of real variables, and the bit cost of solving the resulting systems.

Lean proves the existence of the polynomial-time machine, including the cost of writing the output. The proof uses a smooth penalty argument for a near-optimal projector and verifies the real feasibility algorithm internally. It does not follow every intermediate lemma in the paper. The executable reference search is exhaustive.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean and Mathlib to version 4.31.0.

```sh
git clone https://github.com/TTYmath/FairPCA_Lean.git
cd FairPCA_Lean
lake exe cache get
./verify.sh
lake env lean examples/TwoGroups.lean
```

[`verify.sh`](verify.sh) builds the library, runs the [axiom audit](Audit.lean), checks the [tests](Tests.lean) and [specialization examples](examples/DegreeDrop.lean), and replays the project modules with `leanchecker`. To reduce peak memory use, run `REPLAY_THREADS=1 ./verify.sh`.

The [verification log](verification.txt) records a successful kernel replay of all 269 project modules. The audit checked 4,845 theorem declarations and found only `propext`, `Classical.choice` and `Quot.sound`.
