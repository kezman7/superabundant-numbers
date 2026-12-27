# Superabundant numbers and prescribed divisibility

Lean supplement for *Bounds for superabundant numbers not divisible by a prescribed integer*.
Lean **4.34.0**, Mathlib **5ed2965256430c3649e86755f9576b54eca72435**.
The root import is `SuperabundantBounds`. All original proof modules,
including ExactTables and AsymptoticTransfer, are retained. This modular
release supersedes the earlier single-file snapshot and separate audits.

## Reproduce

Install elan, Git and Python 3, unpack the archive, enter the directory
containing lakefile.toml, and run:

```sh
lake exe cache get
LEAN_NUM_THREADS=2 python3 verify_project.py
```

Python uses only the standard library. It inventories the named project
theorems, invokes Lake to build the root, runs Lean on Audit.lean, checks
the axiom list, and writes verification/summary.json, verification/axioms.txt and verification/statements.txt.
Without Python: `lake build SuperabundantBounds`, then `lake env lean Audit.lean`.
The two enumeration modules can take several minutes. The first run needs
network access for Lean and Mathlib. Do not change the pinned manifest.

## Proof map

- Core, ClassicalProofs, Structure, UpperBounds, Envelopes, Refinements and
  VerifiedPaper: structural results, finiteness, reduction to prime powers
  and explicit bounds. See hasClassicalStructure, M_reduction_verified and
  M_upper_verified. LowerBounds, CAConstruction and CAMinimality prove
  existence and minimality at the prescribed CA threshold.
- ExactCA: leastL_3_2, leastL_3_4 and leastL_23_1 identify the least
  maximizers as 120, 2021649740510400 and 6983776800. The comparison with
  1/b reduces to comparing p S^b with (S+1)^b for S=p+...+p^k. Strict
  inequalities separate every other prime, and leastL_spec handles ties
  at the prescribed prime. No floating point evaluation is involved.
- ExactTables: table2 through table50, table759 and factorRow... give
  cardinalities, maxima and factorization identities. Exception81 gives
  exceptional81_exact, exceptions81_card and M81_verified.
- PNTBridge adapts both PNT limits from PrimeNumberTheoremAnd. See
  THIRD_PARTY.md for provenance. LargestPrime proves largest_equivalent
  and aeSeven_verified. Two distinct repeated primes can be traded for
  a new prime just above the largest one. The resulting bound r² ≤ 100p
  for repeated prime factors gives log n ≤ θ(p)+30√p log p. Thus
  units_verified (Proposition 5.3) has no external analytic hypothesis.
- AsymptoticTransfer contains the original conditional transfer lemmas.
  FinalLimits proves the unrestricted joint limit by a separate route.
  Uniform then proves AEexponents and supplies it to the original route.
  See [the proof guide](verification/proof-guide.md) for the dependency order.

## Unrestricted asymptotic results

All names below are in the namespace SuperabundantBounds.

| Lean declaration | Result |
| --- | --- |
| windows_verified, pairs_verified | WindowInput and PairInput, proved rather than assumed |
| tail_upper_verified, large_upper_verified | upper bounds including fixed primes with growing exponents |
| theorem51_verified | both limits as q^a tends to infinity, without exponent restrictions |
| logarithms_verified | log L divided by log M tends to one |
| corollary52_verified | limit for arbitrary integers d tending to infinity |
| units_verified | Proposition 5.3 for sequences of SA numbers tending to infinity |
| aeExponents_verified | uniform upper estimate (5.5) in the form AEexponents |
| original_transfer_verified | original conditional theorem applied to proved inputs |

For a short type check run `lake env lean Statements.lean`.
The output is recorded in verification/statements.txt. This includes checks
of the unrestricted statements, independently of counting axioms. The
general-purpose conditional lemmas remain available.

## Scope of the checks

The five new modules Prices, Indices, Geometry, FinalLimits and Uniform were
compiled in dependency order with the pinned compiler, reusing the compiled
previous release and Mathlib. The consolidated root, Audit.lean and
Statements.lean were then checked with Lean. The release includes only
sources and reports, not build caches. The clean Lake commands above are
provided for reproduction; this update used the local incremental build.

The source scan excludes comments and checks the proof modules for proof
placeholders, native decision shortcuts and new axiom declarations. The
audit records transitive axioms for named project theorems and three PNT
exports. This is not a second kernel implementation, a count of independent
mathematical results, or an assertion that every sentence of the manuscript
was transcribed. In particular, AEexponents is the upper estimate with
arbitrary multiplicative slack, not a claim about sharper error terms in
the literature. The Python driver verifies Lean; it is not a separate
numerical supplement.
