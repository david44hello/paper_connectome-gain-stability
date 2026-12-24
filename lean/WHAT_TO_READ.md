# What to read

This guide explains what the Lean files prove about *Thirty Neurons Drive Runaway Activity in a Simulated Fruit-Fly Brain* and where to look.

## The short version

1. `RegistryChallenge.lean` has one theorem, `connectome_gain_stability_theorems`, with an open proof. It contains Theorems 1 to 4, Corollary 1 and the bound for $|W|$ of Section 3. It imports Mathlib only.
2. The statement begins with an abbreviation for every notion of the paper, each with a comment. Then come the parts in the order of the paper, each with its number.
3. `ConnectomeGain/Paper/Statements.lean` has the same results as separate theorems, with the definitions of `ConnectomeGain/Defs/Basic.lean`. The proofs are in `ConnectomeGain/Proofs/`, and `RegistrySolution.lean` puts them together.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The notions

The names are those of the compared statement. A name in brackets is the one in the library, if it differs by more than a capital letter.

- **Networks.** Neurons are the elements of a finite nonempty type `ι`, and `W i j` is the weight from neuron `j` to neuron `i`. `nrm2` is the Euclidean norm.
- **Spectra.** `specAbs W` is $\alpha_{\max}(W)$, the largest real part of a complex eigenvalue, `specRad W` is $\rho(W)$, `absMat W` is $|W|$.
- **Contraction.** `scaled d W` is $DWD^{-1}$ with $D=\mathrm{diag}(d)$, and `symPart` is the symmetric part. `muHat d W` and `nuHat d W` are $\hat\mu_D(W)$ and $\hat\nu_D(W)$ of Eq. (3), `muDiag W` and `muNorm W` their infima over positive $d$, Eq. (4).
- **Floors.** `hFloor W` is $\mathcal H(W)$, the largest $\alpha_{\max}(W_{SS})$ over nonempty sets S. `floorF W E Inh` is $F(W)$, Eq. (7).
- **Dynamics.** All time constants are positive, and $g>0$. `slopeBounded g φ` is condition (2): every difference quotient of every $\varphi_i$ lies in $[0,g]$. `isSol τ W φ I x` (`IsSolution`) says that x is continuous on $[0,\infty)$ and has at every $t\ge0$ the right derivative $T^{-1}(-x(t)+W\varphi(x(t))+I(t))$. This covers all drives for which there are such solutions, for example continuous ones. `isEq` (`IsEquilibrium`) is an equilibrium.
- **Certificates.** `isPosChol L` (`IsPosCholFactor`): L is lower triangular with positive diagonal. `qfBound M c`: $|y^\top My|\le c\,\|y\|_2^2$ for all y.
- **Clarke subgradients.** `isClarkeSubgrad f x ξ` (`IsClarkeSubgradient`): $\langle\xi,v\rangle\le f^\circ(x;v)$ for every v, where $f^\circ$ is Clarke's directional derivative with values in the extended reals.
- **Cycles.** `isDirCycle W c` is a directed cycle of distinct neurons, `isSCC W C` a strongly connected component, `chiEI W` is $\alpha_{\max}(W)/\rho(|W|)$.
- **Gains.** `resM g W ω` and `resM0 g W` (`resolventM`, `resolventM0`) are $M(i\omega)=gW((1+i\omega)I-gW)^{-1}$ and $M(0)$. `ssvReal M` is the real structured singular value $\mu_{\mathcal D_{\mathbb R}}(M)$ and `destabAmp g W` is $\delta g_{\mathrm{crit}}$, an infimum. Both have values in $[0,\infty]$.

## The parts and their conditions

| Paper | Theorems in the library | Conditions to know |
| --- | --- | --- |
| 1 (1), Eq. (5) | `thm1_1_sandwich`, `thm1_1_dale_invariance`, `thm1_1_example` | every real W, reducible ones too |
| 1 (2) | `thm1_2_scale` | the ratio is stated for a nonzero denominator |
| 1 (3) | `thm1_3_equiv`, `thm1_3_ges`, `exists_solution` | constant drive, $g\,\mu_{2,\mathrm{diag}}(W)<1$. There is one equilibrium, every initial state has a solution on $[0,\infty)$, and every solution obeys the exponential bound, with constants that do not depend on the solution |
| 1 (4) | `thm1_4a_linear_incremental`, `thm1_4b_nonlinear_incremental` | two given solutions with the same drive. Linear dynamics: $g\,\mu_{2,\mathrm{diag}}(W)<1$. All activations: $g\,\hat\nu_D(W)<1$ for some D, which exists if $g\,\mu_{\mathrm{norm},\mathrm{diag}}(W)<1$ |
| 1 (5) | `thm1_5_clarke_subgradient`, `thm1_5_clarke_full`, `thm1_5_cholesky_exact`, `thm1_5_ritz` | exact arithmetic |
| 1 (5), Eq. (6) | `thm1_5_float_certificate` | the two rounding bounds are hypotheses |
| 1 (6), Eq. (8) | `thm1_6_floor` | $W_{EE}\ge0$ for the set E |
| 1 (6), witness | `thm1_6_witness` | with $T=I$, the eigenvalue has real part $-1+g\,\mathcal H(W)$. If $\mathcal H(W)>0$, the mode grows for $g>1/\mathcal H(W)$ and does not decay at $g=1/\mathcal H(W)$ |
| 1 (6), obstruction | `thm1_6_no_gas` | with $T=I$ and no drive, $\mathcal H(W)>0$ and $g\ge1/\mathcal H(W)$. If $\mathcal H(W)\le0$, nothing is claimed |
| Section 3 | `sec3_unsigned_upper_bound` | |
| Corollary 1, Eq. (11) | `cor1_pencil_certificate`, `exists_solution` | the rounding bounds are hypotheses. $g\in(0,1/U_L]$, or every $g>0$ if $U_L\le0$ |
| 2 (1), (2) | `thm2_1_chi`, `thm2_2_wielandt`, `thm2_2_cycles`, `thm2_2_dale_cycle`, `thm2_2_dale_chi`, `thm2_2_reducible` | $\rho(\lvert W\rvert)>0$. The equalities need an irreducible $\lvert W\rvert$. Dale matrices: $W=A\,\mathrm{diag}(s)$ with $A\ge0$ and $s_j=\pm1$. For the negative cycles $\chi_{EI}(W)<1$ |
| 2 (3) | `thm2_3a_static`, `thm2_3a_heterogeneous_example`, `thm2_3b_classes` | the classes are for equal time constants. Classes II and III need a simple leading eigenvalue, or a simple leading pair, with a strict gap |
| 3 (1), Eq. (12) | `thm3_1_sensitivity`, `thm3_1_alpha_differentiable`, `thm3_1_alpha_frechet` | the first theorem is for a given differentiable branch of eigenpairs. The other two need no branch, but a simple leading eigenvalue with a strict gap |
| 3 (2) | `thm3_2_sparse` | the linear term only |
| 3 (3)(a) | `thm3_3a_radius`, `thm3_3a_destabilization` | $-I+gW$ is Hurwitz, and a change $\Delta$ destabilizes if $-I+g(I+\Delta)W$ is not. This is the network with equal time constants |
| 3 (3)(b), Eq. (13) | `thm3_3b_rank_k` | $-I+gW$ is Hurwitz. One neuron: there is a real root exactly if $M_{ii}(0)\ne0$, and a positive one exactly if $M_{ii}(0)>0$. A uniform boost: the least positive root exists if $M_{SS}(0)$ has a positive real eigenvalue |
| 4 (1) | `thm4_1_modular` | no module is empty, $\hat\mu_{D_a}(W_{aa})<1/g$ for each module, and the comparison matrix with the entries $\hat\mu_{D_a}(W_{aa})-1/g$ and $\lVert D_aW_{ab}D_b^{-1}\rVert_2$ is Hurwitz |
| 4 (2)(a), Eq. (14) | `thm4_2a_steady` | $g\,\hat\mu_D(W_{PP})<1$. It compares two given equilibria of the periphery with the same own drive, under two vectors of central rates |
| 4 (2)(b), Eq. (15) | `thm4_2b_dynamic` | $g\,\hat\nu_D(W_{PP})<1$. It compares two given solutions of the periphery with the same own drive, under two time-dependent central rates. The upper limits have values in $[0,\infty]$ |

**The two peripheral bounds in words.** Fix a positive scaling D of the peripheral neurons, and let $\Delta u$ be the difference of the central rates. In Eq. (14) the difference of the peripheral rates is at most $g/(1-g\hat\mu)$ times $\|DW_{PC}\Delta u\|_2$ in the norm $\|D\,\cdot\,\|_2$, and the difference of the states at most $1+g\hat\nu/(1-g\hat\mu)$ times this number. In Eq. (15) the upper limit of $\|D(x(t)-y(t))\|_2$ for $t\to\infty$ is at most $\sqrt{\tau_{\max}/\tau_{\min}}/(1-g\hat\nu)$ times the upper limit of $\|DW_{PC}\Delta u(t)\|_2$.

## How the proofs go

1. **Eq. (5).** For $t>\rho(|W|)$ there are positive vectors r, l with $|W|r\le tr$ and $|W|^\top l\le tl$, from the resolvent of $|W|$. They give a scaling, and Schur's test gives the bound t. The paper uses Perron vectors of $|W|+\varepsilon\mathbf 1\mathbf 1^\top$.
2. **Theorem 1 (3).** In the variable $x+c\,\varphi(x)$ the equation for the equilibrium becomes strongly monotone and Lipschitz, so Banach's fixed point theorem applies. The paper uses the Brouwer degree. The solutions on $[0,\infty)$ are put together from local ones of equal length, because the right-hand side is globally Lipschitz. The decay comes from the Lyapunov function of the paper.
3. **Theorem 2.** The theorem of Perron and Frobenius in its weak form, and the case of Wielandt's theorem that compares W with $|W|$ for real signs, are proved here. The general theorem of Wielandt with complex phases is not stated.
4. **Theorem 3.** The determinants come from factoring the perturbed matrix. The infimum over all destabilizing perturbations agrees with the one over crossings of the imaginary axis, because the eigenvalues depend continuously on the perturbation.
5. **Theorem 4.** A Hurwitz comparison matrix has positive vectors that give the weights of the modules. The dynamic bound uses a differential inequality for $\|DT^{1/2}(x-y)\|_2^2$.

## Where Lean and the paper differ

- **Solutions.** The paper also allows drives that are only locally integrable, with solutions in the sense of almost every time. Lean has right derivatives at every time.
- **Rounding.** Lean has numbers for the rounding bounds as hypotheses. The constants $\gamma_k$ and the formulas for $\epsilon_H$ and $\epsilon_M$ do not appear.
- **Theorem 1 (6).** The sets E and I need not be the two parts of a Dale partition.
- **Theorem 3 (3).** The smallest amplitudes are infima. It is not stated that they are attained.

## What is not covered

- The numerical results of Section 4 and the data of Section 3: they are outputs of computer runs, not theorems.
- Computer arithmetic itself.
- The remark in the proof of Theorem 1 (6) that $F(W)<\mathcal H(W)$ occurs for a 4 × 4 matrix, and the remark in Theorem 3 (3)(b) that an oscillation can come before the static singularity.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
