<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved, given cited theorems from the literature and a short step of this paper's own proof (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_connectome-gain-stability/
<!-- LIVE-LINKS-END -->

# Lean proofs: scale-free contraction bounds, saturation floors and gain sensitivity in connectome rate models

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_connectome-gain-stability).

This folder proves in Lean 4, with Lean's mathematical library, the mathematical theorems of the paper (Theorems 1–4 and Corollary 1, Section 2) for firing-rate networks `T ẋ = −x + W φ(x) + I(t)` with arbitrary positive time constants and arbitrary monotone `g`-Lipschitz activations: the contraction sandwich `α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)`; global exponential stability and incremental contraction; the exact Cholesky criterion, the Clarke subdifferential and the real-arithmetic step of the floating-point certificates; the saturation floor `F(W) ≤ 𝓗(W) ≤ μ_{2,diag}(W)` and its instability witness; the sign-cancellation ratio and its cycle characterization; the gain-sensitivity, structured-singular-value and rank-`k` static singularity laws; and the modular and peripheral input-to-state bounds. Every theorem uses only Lean's three standard axioms. The Perron–Frobenius and Wielandt theorems that the paper cites are proved here. Floating-point arithmetic is outside the formalization: in the two certificate theorems, the backward-error and rounding bounds enter as explicit hypotheses. The paper's numerical results on connectome data are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 37 distinct declarations across 37 mapped rows (10 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
