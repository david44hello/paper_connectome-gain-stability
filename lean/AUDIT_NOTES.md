# Notes on scope

## Assumptions

No file declares an axiom. The compared statement has two places with outside input, Eq. (6) of Theorem 1 (5) and Eq. (11) of Corollary 1. There the hypotheses say how far the computed matrices are from the exact ones:

- **The computed factor.** $\hat L\hat L^\top=\hat A_0+\Delta A$ with $|y^\top\Delta A\,y|\le\gamma\,\|\hat L\|_F^2\,\|y\|_2^2$. This is the conclusion of Theorem 10.3 in N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition, 2002, for the Cholesky factorization, with $\gamma=\gamma_{n+1}$.
- **The computed matrix.** $\hat A_0$ differs from $\mu_0I-H(D)$ by at most $\epsilon_H$ as a quadratic form. The paper derives a formula for $\epsilon_H$ from the arithmetic.

Everything else follows from the conditions of the paper on the data.

## Can the conditions hold together?

- **Theorem 1 (3), (4).** $W=0$ and every $g>0$, or any W and g small. For (3) and (4)(a) also $W=-I$ and every $g>0$, because there $\mu_{2,\mathrm{diag}}(W)=-1$.
- **Theorem 1 (5), Corollary 1.** Exact arithmetic satisfies the hypotheses with all error terms zero: every matrix with $\mu_0>\hat\mu_D(W)$ has the exact factor.
- **Theorem 1 (6).** $\mathcal H(W)>0$ holds, for example, if some $W_{ii}>0$, or if W has no negative entry and at least one directed cycle.
- **Theorem 2.** $W=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ is irreducible with $\chi_{EI}=1$, and $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ with $\chi_{EI}=0$. The second matrix plus I is in Class III.
- **Theorem 3.** Every W with a simple leading eigenvalue and a strict gap. $-I+gW$ is Hurwitz for small g.
- **Theorem 4.** Modules without connections between them give a diagonal comparison matrix with negative entries.

## Conventions

- **At least one neuron.** Every index set of neurons is nonempty, and in Theorem 4 (1) every module is nonempty. The central part in Theorem 4 (2) may be empty, then its input is zero.
- **Positive scalings.** All scalings d and all time constants are positive.
- **Drives.** The drive $I(t)$ is any function for which the given solutions exist.
- **Values in $[0,\infty]$.** The structured singular value, $\delta g_{\mathrm{crit}}$ and the upper limits in Eq. (15). The infimum over an empty set of perturbations is $\infty$, and then the structured singular value is 0, as in the literature.
- **Order.** The Cholesky factors need an order of the neurons. It is an arbitrary linear order.

## Default values

Lean gives a value to every expression, for example 0 to $x/0$ and to the supremum of an empty or unbounded set of real numbers. The hypotheses exclude these cases:

- **Quotients.** Ratios of $\mu_{2,\mathrm{diag}}$ have the hypothesis that the denominator is not 0. In $DWD^{-1}$ all $d_i>0$. $\chi_{EI}$ is used for $\rho(|W|)>0$ only, $1/\mathcal H(W)$ for $\mathcal H(W)>0$, $1/U_L$ for $U_L>0$, $1/\alpha_{\max}(W)$ for $\alpha_{\max}(W)>0$, and $u_iv_i/(u^\top v)$ for $u^\top v\ne0$. In Eq. (14) and (15) the denominators are positive by the condition on g.
- **Suprema.** The spectrum of a nonempty complex matrix is finite and nonempty, so $\alpha_{\max}$, $\rho$ and $\mathcal H$ are maxima. The unit sphere is compact and nonempty, so $\hat\mu_D$ and $\hat\nu_D$ are maxima.
- **Infima.** $\mu_{2,\mathrm{diag}}(W)$ is bounded below by $\alpha_{\max}(W)$, and $\mu_{\mathrm{norm},\mathrm{diag}}(W)$ by 0.
- **Inverses of matrices.** If $-I+gW$ is Hurwitz, $(1+i\omega)I-gW$ is invertible for every real ω, so M(iω) and M(0) are the resolvents of the paper.
- **Derivatives.** `HasDerivAt`, `HasFDerivAt` and `HasDerivWithinAt` say that the derivative exists.
- **Upper limits.** The directional derivative of Clarke has values in the extended reals, and Eq. (15) in $[0,\infty]$, so they always exist.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
