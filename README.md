# Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25367781](https://doi.org/10.5281/zenodo.25367781)).

A wiring diagram of a brain gives the weights between the neurons, but not their gains and time constants. Which stability properties follow from the weights alone? The theorems of the paper answer this for firing-rate networks. The simulations and the numerical results on connectome data are not part of the formalization.

## The model

A network of $`n\ge 1`$ neurons with a real weight matrix $`W`$ follows

```math
T\dot x(t)=-x(t)+W\varphi(x(t))+I(t),\qquad 0\le\frac{\varphi_i(a)-\varphi_i(b)}{a-b}\le g ,
```

with a gain bound $`g>0`$, arbitrary positive time constants $`T=\mathrm{diag}(\tau)`$ and arbitrary activations $`\varphi_i`$ of this kind. Write $`\alpha_{\max}`$ for the largest real part of an eigenvalue, $`\rho`$ for the spectral radius and $`|W|`$ for the entrywise modulus. For a positive diagonal $`D`$ let $`\hat\mu_D(W)`$ be the largest eigenvalue of the symmetric part of $`DWD^{-1}`$ and $`\hat\nu_D(W)`$ its spectral norm. $`\mu_{2,\mathrm{diag}}(W)`$ and $`\mu_{\mathrm{norm},\mathrm{diag}}(W)`$ are the infima over $`D`$.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has one theorem with all results of this table. It imports Mathlib only, and every notion is an abbreviation inside the statement. The library in `lean/ConnectomeGain/` proves the parts, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) puts them together.

| Paper | Result |
| --- | --- |
| Theorem 1 (1), (2) | $`\alpha_{\max}(W)\le\mu_{2,\mathrm{diag}}(W)\le\mu_{\mathrm{norm},\mathrm{diag}}(W)\le\rho(\lvert W\rvert)`$, and what a positive factor and column signs change |
| Theorem 1 (3) | if $`g\,\mu_{2,\mathrm{diag}}(W)<1`$: one equilibrium for every constant drive, a solution for every initial state, and exponential convergence of every solution to the equilibrium |
| Theorem 1 (4) | two solutions with the same time-dependent drive approach each other exponentially, for linear $`\varphi`$ if $`g\,\mu_{2,\mathrm{diag}}(W)<1`$ and for all $`\varphi`$ if $`g\,\mu_{\mathrm{norm},\mathrm{diag}}(W)<1`$ |
| Theorem 1 (5) | the Clarke subdifferential of $`\hat\mu_D(W)`$, the exact Cholesky criterion, Ritz values, and the certified bound (6) given the rounding bounds |
| Theorem 1 (6) | $`F(W)\le\mathcal H(W)\le\mu_{2,\mathrm{diag}}(W)`$ with the largest $`\alpha_{\max}`$ of a principal submatrix, $`\mathcal H(W)`$. $`F(W)`$ is the largest of $`\alpha_{\max}(W)`$, $`\rho(W_{EE})`$ and $`\alpha_{\max}(W_{II})`$ for a set E with $`W_{EE}\ge0`$ and any set I. If $`\mathcal H(W)>0`$ and $`g\ge1/\mathcal H(W)`$, some admissible $`\varphi`$ has, with all time constants 1, no point that attracts every solution |
| Section 3 | $`\mu_{2,\mathrm{diag}}(W)\le\mu_{2,\mathrm{diag}}(\lvert W\rvert)`$ |
| Corollary 1 | a certificate for $`\alpha_{\max}(W)<U_L`$ from two Cholesky factors, given the rounding bounds |
| Theorem 2 (1), (2) | $`\alpha_{\max}(W)\le\rho(\lvert W\rvert)`$, and for irreducible $`\lvert W\rvert`$ with $`\rho(\lvert W\rvert)>0`$ equality exactly if every directed cycle has a positive product of weights |
| Theorem 2 (3) | static singularities do not depend on the time constants, and for equal time constants the first crossing has three classes |
| Theorem 3 (1), (2) | the derivative of a simple leading eigenvalue in the gains, and the linear bound for $`k`$ changed gains |
| Theorem 3 (3) | the infimum of the sizes of the real diagonal changes of the gains that destabilize the network with equal time constants, and the $`k\times k`$ determinant for static singularities |
| Theorem 4 (1) | contraction of the network from a Hurwitz comparison matrix of its modules, if $`g\,\hat\mu_{D_a}(W_{aa})<1`$ in every module |
| Theorem 4 (2) | two bounds for the influence of the centre on a contracting periphery: one compares two given equilibria, the other two given solutions |

**What is a hypothesis.** Computer arithmetic is not modelled. In Eq. (6) and Eq. (11) the rounding bounds for the computed matrices are hypotheses, among them Higham's backward error bound for the Cholesky factorization. No other published theorem is assumed: the theorem of Perron and Frobenius and the equality case of Wielandt's theorem that the paper uses are proved here.

**A difference from the paper.** Solutions are continuous with a right derivative at every time. Drives that are only locally integrable are not covered.

The guide in the folder [`lean`](lean/README.md) explains the notation, the conditions of each part and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
