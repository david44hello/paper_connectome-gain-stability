# What is proved, and what is outside the formalization

The paper studies continuous-time firing-rate networks `T ẋ = −x + W φ(x) + I(t)` on a signed synaptic weight matrix `W`, with arbitrary unknown positive time constants `T = diag(τ)` and arbitrary monotone `g`-Lipschitz activations `φ`. Its mathematical part (Section 2) consists of Theorems 1–4 and Corollary 1: scale-free diagonal contraction bounds and their Cholesky certificates, a principal-subgraph saturation floor, a sign-cancellation ratio and its cycle characterization, gain-sensitivity and static-singularity laws, and modular and peripheral input-to-state stability bounds. Its Section 4 applies these laws numerically to connectome data.

This folder proves in Lean 4, with Lean's mathematical library, the theorems of Section 2 and one claim of Section 3. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists every claim of the paper with its Lean theorem, or the reason it is not formalized.

## How the paper's objects are written in Lean

All definitions are in `ConnectomeGain/Defs/Basic.lean`.

- **Neurons and matrices.** Neurons are indexed by an arbitrary finite type `ι`; `W : Matrix ι ι ℝ`, with `W i j` the weight from neuron `j` to neuron `i`. Vectors are functions `ι → ℝ`. The Euclidean norm is written out as `nrm2 x = √(x ⬝ᵥ x)`.
- **Spectra.** `specAbs W` (`α_max`) and `specRad W` (`ρ`) are the largest real part and the largest modulus of the complex eigenvalues of `W`. `absMat W` is `|W|`.
- **Contraction parameters.** `scaled d W = D W D⁻¹` for `D = diag(d)`. `muHat d W` (`μ̂_D`) is the largest value of `xᵀ H(D) x` on unit vectors, `H(D) = (D W D⁻¹ + (D W D⁻¹)ᵀ)/2`, which is the largest eigenvalue of `H(D)`. `nuHat d W` (`ν̂_D`) is the spectral norm of `D W D⁻¹`. `muDiag W` and `muNorm W` are their infima over positive `d`.
- **Floors.** `hFloor W` is `𝓗(W)`, the largest `α_max(W_SS)` over nonempty sets `S`. `floorF W E Inh` is `F(W) = max(α_max(W), ρ(W_EE), α_max(W_II))`, omitting an empty block.
- **Dynamics.** `SlopeBounded g φ` is condition (2). `IsSolution τ W φ I x` says that `x` is continuous on `[0, ∞)` and has, at every `t ≥ 0`, the right derivative `T⁻¹(−x(t) + W φ(x(t)) + I(t))`. This covers every drive for which such solutions exist, for example continuous and right-continuous piecewise-continuous drives.
- **Gain perturbations.** `resolventM g W ω = gW((1 + iω)I − gW)⁻¹` and `resolventM0 g W = gW(I − gW)⁻¹`. `ssvReal M` is the real structured singular value `μ_{𝒟_ℝ}(M)` and `destabAmp g W` is the infimum of `‖Δ‖_∞` over the `Δ` for which `−I + g(I + Δ)W` has an eigenvalue on the imaginary axis. Both take values in `[0, ∞]`.
- **Clarke subgradients.** `clarkeDirDeriv f x v` is Clarke's generalized directional derivative, valued in the extended reals, and `IsClarkeSubgradient f x ξ` says `⟨ξ, v⟩ ≤ f°(x; v)` for every `v`.

## What is proved

Using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for every nonempty finite set of neurons:

- **Theorem 1(1)–(2):** `α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)` for every real `W`; invariance of `ν̂_D` under Dale column-sign flips; `μ_{2,diag}(−cI) = −c` and `μ_{norm,diag}(−cI) = c`; positive homogeneity of `μ_{2,diag}` and `α_max`.
- **Theorem 1(3):** if `g μ_{2,diag}(W) < 1`, then for every constant input, every `T ≻ 0` and every `φ` obeying (2), there is a unique equilibrium, and every solution converges to it exponentially, with constants independent of the initial state.
- **Theorem 1(4):** exponential incremental contraction for linear dynamics under `g μ_{2,diag}(W) < 1`, and in `‖D T^{1/2}(x − x̃)‖₂` for nonlinear dynamics under `g ν̂_D(W) < 1`, for any common drive.
- **Theorem 1(5):** the Clarke subgradient `v ⊙ (W_D v − W_Dᵀ v)` and the full Clarke subdifferential (the convex hull over unit top eigenvectors); the exact Cholesky criterion `μ̂_D(W) < μ` iff `μI − H(D) = LLᵀ` with positive pivots; the Ritz-value bounds.
- **Theorem 1(6):** `F(W) ≤ 𝓗(W) ≤ μ_{2,diag}(W)`; the linear witness has an eigenvalue with real part `−1 + g𝓗(W)`; for `g ≥ 1/𝓗(W) > 0` some admissible activation leaves no globally attracting point.
- **Theorem 2:** when `ρ(|W|) > 0`, `χ_EI(W) ≤ 1` and its scale invariance; for irreducible `|W|`, `χ_EI(W) = 1` iff `ΣWΣ = |W|` for a signature `Σ`, iff every directed cycle has positive sign product, and for Dale matrices iff every directed cycle contains an even number of inhibitory neurons; for reducible `W`, `χ_EI(W) < 1` gives a negative cycle in every Perron-dominant strongly connected component; the static singularity law and its independence of `T`; an example, in dimension two, of heterogeneous time constants giving a nonzero imaginary eigenvalue of `T⁻¹(−I + gW)` at a gain below `1/α_max(W)`; the three uniform-`τ` crossing classes.
- **Theorem 3:** the first-order drift `λ₁uᵢvᵢ/(uᵀv)` along any differentiable eigenpair branch, for post- and pre-synaptic gains, and the conservation identity; at a simple leading eigenvalue with a strict gap, differentiability of `α_max` in each gain and jointly in the gain vector, with derivative the real part of that drift, `Re(λ₁uᵢvᵢ/(uᵀv))`; the sparse `k`-neuron bound; the imaginary-axis determinant equivalences, `δg_crit = 1/sup_ω μ_{𝒟_ℝ}(M(iω))` (an infimum), its equality with the infimum of `‖Δ‖_∞` over gain perturbations that make `−I + g(I + Δ)W` lose Hurwitz stability, and `μ_{𝒟_ℝ} ≤ μ_{norm,diag}`; the rank-`k` static singularity law with its single-neuron and uniform-boost roots.
- **Theorem 4:** the modular block-comparison bound; the conditional peripheral equilibrium leakage bounds (14); the dynamic input-to-state bound (15).
- **Section 3:** `μ̂_D(W) ≤ μ̂_D(|W|)` and `μ_{2,diag}(W) ≤ μ_{2,diag}(|W|)`.

Given Higham's backward-error bound and the rounding bounds as hypotheses on the computed matrices:

- **Theorem 1(5), equation (6):** the certificate `U_diag(W; D)` bounds `μ̂_D(W)` and `μ_{2,diag}(W)` strictly from above.
- **Corollary 1, equation (11):** `P = D P_D D ≻ 0`, the strict pencil inequality, `α_max(W) < U_L`, and exponential stability of `τż = (−I + gW)z` for every `g ∈ (0, 1/U_L]` (every `g > 0` when `U_L ≤ 0`).

## Inputs taken as given

- **Floating-point arithmetic.** IEEE-754 arithmetic is outside this formalization. In Theorem 1(5) and Corollary 1, the conclusions of Higham's backward-error analysis of Cholesky factorization (N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Theorem 10.3) and of the matrix-formation rounding analysis enter as explicit hypotheses on the computed matrices. The Lean theorems prove the exact real-arithmetic deductions that turn them into certified bounds.

## Where a Lean proof takes another route

- **Theorem 1(1), `μ_{norm,diag}(W) ≤ ρ(|W|)`.** The paper uses Perron vectors of `|W| + ε𝟏𝟏ᵀ`. The Lean proof uses, for each `t > ρ(|W|)`, positive vectors `r, ℓ` with `|W| r ≤ t r` and `|W|ᵀ ℓ ≤ t ℓ` (from the resolvent of `|W|`), and the same Schur test.
- **Theorem 1(3), existence of the equilibrium.** The paper uses Brouwer degree. The Lean proof writes the equilibrium equation in the variable `t = x + cφ(x)`, shows that the resulting map is strongly monotone and Lipschitz for a suitable `c`, and applies Banach's fixed-point theorem.
- **Perron's and Wielandt's theorems.** The weak Perron–Frobenius theorem (`ρ(A)` is an eigenvalue of every nonnegative `A`) and the related positive-resolvent argument (positive vectors `r` with `A r ≤ t r` for `t > ρ(A)`), used in Theorems 1(1), 1(6), 2(2) and 4(1), and the instance of Wielandt's theorem (R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Theorem 8.4.5) used in Theorem 2(2), are proved in this folder.

## What is outside the formalization

- The numerical results of Section 4 (certified values, Lanczos estimates, spiking simulations and permutation statistics): they are outputs of computer runs on connectome data.
- IEEE-754 floating-point arithmetic itself, the constants `γ_k` and the formation-error formula `ε_H` (see "Inputs taken as given").
- Almost-everywhere solutions for drives that are only locally integrable (Theorems 1(4) and 4(2)(b) are proved for the solutions described above).
- The example, asserted inside the proof of Theorem 1(6), of a 4×4 zero-diagonal Dale matrix with `F(W) < 𝓗(W)`.

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 37 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md) for all 37; `PrintAxioms.lean` prints ten of them). For the two theorems with the floating-point bounds as hypotheses, this concerns the deduction; the hypotheses themselves are not proved.
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again in seven checker runs, and all seven passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32, two runs of one implementation).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.
