# Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v4
**Permanent record:** https://mathpreprints.org/EFTVL.EXMIV
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25549541
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25367781
**Hexagon preprint:** https://hexagonmath.org/2612.05127
**Timestamp proofs:** https://github.com/david44hello/paper_connectome-gain-stability/tree/main/timestamps

[Read the v3 paper](paper/connectome_gain_stability_v4.pdf) · [v3 LaTeX source](paper/connectome_gain_stability_v4.tex)

## Abstract

Whole-brain wiring diagrams are now complete, but a wiring diagram omits neuronal gains, membrane time constants and neuromodulatory state, so it has been unclear which dynamical properties the wiring fixes on its own. For firing-rate models Tẋ = −x + Wφ(x) + I with arbitrary unknown positive time constants and arbitrary monotone g-Lipschitz activations, we prove four scale-free laws: a diagonal contraction bound μ_{2,diag}(W) with an outward-rounded IEEE-754 Cholesky certificate, together with a principal-subgraph saturation floor F(W) ≤ H(W) ≤ μ_{2,diag}(W) (when H(W) > 0, no stability criterion that is uniform over all such activations and time constants can certify global asymptotic stability for g ≥ 1/H(W)); a Harary–Wielandt cycle characterization of the sign-cancellation ratio α_max(W)/ρ(|W|); exact gain-sensitivity and rank-k static-singularity laws; and modular contraction and peripheral input-to-state stability bounds. We apply them to four chemical connectomes: the adult fruit fly *Drosophila melanogaster* (FlyWire v783, 138,639 neurons), the larval fly, and the hermaphrodite and male nematode *Caenorhabditis elegans*. Every peripheral superclass of the adult fly sits 4.2× to 1,304× below the gain-attenuated whole-brain contraction estimate, and certified diagonal bounds lie within 0.3%–5.6% of the saturation floor on 9 of 10 Cholesky-certified signed circuits. In the adult fly, 30 cholinergic lLN1_bc neurons carry 77.6% of the leading-mode weight of the whole-brain model; attenuating only these cells suppresses antennal-lobe runaway in full 138,639-neuron spiking simulations on 20 of 20 paired seeds (38.7× median drop when silenced, while degree-matched controls stay ignited), and the effect replicates on 10 of 10 fresh seeds on a second computer. Neuromodulatory inputs align with the predicted gain-sensitive neurons in both species under degree-, strength- and anatomy-controlled permutation tests.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_connectome-gain-stability/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1 to 4, Corollary 1 and the bound for |W| in Section 3 are proved in Lean, as one statement that contains all of them. The only inputs from outside are rounding bounds, because computer arithmetic is not modelled: in Theorem 1(5), Eq. (6), and in Corollary 1, Eq. (11), Higham's backward error bound for the computed Cholesky factors and a bound for the error in forming the matrices are hypotheses. In Theorems 1(4) and 4(2) Lean takes given solutions that are continuous and have a right derivative at every time (and in Theorem 4(2) given equilibria, without proving their existence), where the paper allows every locally integrable drive. The formula for the drift of the eigenvalue in Theorem 3(1), Eq. (12), is stated along a given differentiable branch of eigenpairs, while differentiability of the spectral abscissa, with the derivative of Eq. (12), is proved without a branch. In Theorem 3(3), the smallest destabilizing amplitudes are infima; attainment is not stated. Not formalized, besides smaller remarks: the formulas for the rounding errors, the example with F(W) < H(W) in the proof of Theorem 1(6), that an oscillatory crossing can occur before the static one in Theorem 3(3)(b), and the data and numerical results of Sections 3 and 4.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000235&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_connectome-gain-stability/

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (39 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:33:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:48:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
