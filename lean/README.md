<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000235](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000235&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and a short step of this paper's own proof (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_connectome-gain-stability/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain

This folder proves Theorems 1 to 4 and Corollary 1 of the paper, and the bound for |W| in its Section 3.

- **One compared statement:** `ConnectomeGainTarget.connectome_gain_stability_theorems` in `RegistryChallenge.lean`. It contains all these results, and each notion of the paper is an abbreviation inside the statement.
- **Hypotheses from outside:** only the rounding bounds for computed matrices in Eq. (6) and Eq. (11). Computer arithmetic is not modelled.
- **Not covered:** the numerical results on connectome data in Section 4.

All proofs use only Lean's three standard axioms. The one file with an open proof is `RegistryChallenge.lean`. It states the compared theorem for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each part is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
