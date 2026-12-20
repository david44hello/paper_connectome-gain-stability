# Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026; wording update, mathematics and Lean source unchanged from `v1`)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25454818](https://doi.org/10.5281/zenodo.25454818) · [Zenodo (`v1`): 10.5281/zenodo.25367782](https://doi.org/10.5281/zenodo.25367782) · [latest version: 10.5281/zenodo.25367781](https://doi.org/10.5281/zenodo.25367781)  
**Lean 4 formalization (`v1`/`v2`, unchanged):** https://github.com/david44hello/paper_connectome-gain-stability/tree/v1/lean

This repository contains the frozen manuscript (`v2`), public LaTeX source with figures and bibliography, the companion computational replay archive (`connectome_stability_archive.tar.gz`), and the Lean 4 formalization companion (`lean/` and `comparator/`, unchanged from `v1`) for *Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain*.

## Summary

For firing-rate models `T ẋ = −x + W φ(x) + I` with unknown positive time constants and arbitrary monotone `g`-Lipschitz activations, we prove scale-free contraction bounds with outward-rounded IEEE-754 Cholesky certificates, a principal-subgraph saturation floor `F(W) ≤ H(W) ≤ μ_2,diag(W)` that no uniform criterion can beat, a Harary–Wielandt cycle law for sign cancellation, exact gain-sensitivity and rank-`k` static-singularity laws, and modular and peripheral input-to-state stability bounds. Applied to adult and larval *Drosophila melanogaster* and hermaphrodite and male *Caenorhabditis elegans* connectomes, the theory identifies 30 cholinergic `lLN1_bc` neurons carrying `77.6%` of the leading-mode weight of the 138,639-neuron fly-brain model; attenuating only these cells suppresses antennal-lobe runaway in full spiking simulations across 20 of 20 paired seeds (`38.7×` median drop when silenced, replicated on 10 of 10 fresh seeds).

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/connectome_gain_stability_v2.pdf` | Frozen `v2` manuscript PDF (25 pages; MD5 `0a3846914a7bbbae7b80681911e70c0b`) |
| `paper/connectome_gain_stability_v2.tex` | Public LaTeX source for `v2` (MD5 `e246fb716e883e4dc70d87f1d99e33f4`) |
| `paper/refs.bib` | Public BibTeX bibliography |
| `paper/figures/` | Four vector figure PDFs |
| `connectome_stability_archive.tar.gz` | Companion computational replay archive (`7.4 MiB`, MD5 `83d5f2557444f4c12888f0854b73feb7`: analysis code, JSON result artifacts, figures, and `40/40` `SHA256SUMS.txt`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`37` mapped declarations across `21` `.lean` files, `0` custom axioms; byte-identical to `v1`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; byte-identical to `v1`) |
| `SHA256SUMS` | SHA-256 checksums for all repository files (manuscript, source, figures, bibliography, companion archive, Lean/comparator files, and metadata) |

## Lean 4 Verification Scope

The main results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; `37` mapped declarations across `21` `.lean` files: `35` proved directly—including Perron–Frobenius, M-matrix positivity, Wielandt's theorem, exact Hurwitz destabilization distance, and joint Fréchet differentiability—and `2` proved given explicit Higham Cholesky backward-error and rounding-bound hypotheses). Specifically, the main mathematical results of Section 2 (Theorems 1–4 and Corollary 1) are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`). The floating-point steps of Theorem 1(5) and Corollary 1 enter as explicit hypotheses; the time-varying-drive statements are proved for continuous solutions with right derivatives; the eigenvalue-drift formula of Theorem 3(1) is proved for a supplied differentiable eigenpair branch (the derivative of the spectral abscissa itself is proved); and the numerical results of Section 4 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript, figures, and bibliography (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, companion replay archive (`connectome_stability_archive.tar.gz`), and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (39 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
