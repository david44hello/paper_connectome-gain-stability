<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Scale-Free Contraction, Saturation Floors, Sign Cancellation, Gain Sensitivity, and Modular Stability of Firing-Rate Connectomes (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of all 37 mathematical theorems of *Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain* ([Concept DOI `10.5281/zenodo.25367781`](https://doi.org/10.5281/zenodo.25367781)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build ConnectomeGain RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 38 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `ConnectomeGainTarget.connectome_gain_stability_theorems` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `ConnectomeGainTarget.connectome_gain_stability_theorems` from `ConnectomeGain`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `ConnectomeGain/` — Pure-Mathlib library (`Defs/Basic.lean`, `Paper/Statements.lean`, and 19 proof modules covering Theorems 1–4, Corollary 1, and Section 3).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
