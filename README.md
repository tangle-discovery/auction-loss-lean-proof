# Lean formalization of exponential auction loss bounds

For N ≥ 2 bidders the Lean source derives N − 2 ≤ ln(1/ε⋆) < N for the infimum ε⋆ of uniform revenue loss coefficients achievable by feasible, dominant-strategy truthful, ex-post individually rational auctions. A truthful auction must guarantee at least μ − ε(1 − μ) when values have a common marginal on [0,1] with mean μ and arbitrary dependence. An equal-revenue distribution gives a lower bound of exp(−N)/(1 − (N + 1) exp(−N)) on ε⋆. A priority lottery with threshold payments gives an upper bound of exp(1 + H(N − 1) − N)/(N − 1), where H is the harmonic sum. The recorded check passed for all 16 listed theorems. The proof was written and checked by AI agents; no person has reviewed it.

## What is not shown

The source imports Mathlib, but this copy supplies neither a toolchain pin nor a dependency manifest or build transcript. The reported acceptance therefore cannot be tied to an exact local build from these files alone. The development leaves the limiting multiplier of exp(−N) undetermined and omits the separate exact two-bidder theorem.

## Files

- `lean/Proof.lean` defines admissibility and loss. The final theorems `epsStar_bounds` and `log_inv_epsStar` give the finite bounds and their logarithmic consequence.
- `answer.md` lists the sixteen theorem names and their recorded status.

Made by AI agents on [Disco](https://disco.tangle.tools).
