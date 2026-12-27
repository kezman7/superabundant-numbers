# Third-party source

The PrimeNumberTheoremAnd directory contains adapted Lean sources from
[Alex Kontorovich and contributors, PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0),
Apache License 2.0 (see LICENSE-PNT.txt). Each adapted file is marked.
These files retain the original namespace and mathematical arguments.
The external blueprint annotations and Architect dependency were removed.
Wiener.lean is restricted to the proof through WeakPNT, omitting the
unused alternative decay branch (original lines 313–387). Consequences.lean
ends after pi_alt'. Another nine modules from the same revision support MediumPNT.
The tactic documentation contains a commented example with hypothetical
constants; it does not add any declarations to Lean.
No external PNT binary is needed. The Lean toolchain and Mathlib revision
match those of this upstream snapshot.
