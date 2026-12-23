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
