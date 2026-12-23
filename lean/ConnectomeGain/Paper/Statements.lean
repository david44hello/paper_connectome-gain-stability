-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import ConnectomeGain.Proofs.GainPencil
public import ConnectomeGain.Proofs.Resolvent
public import ConnectomeGain.Proofs.Floor
public import ConnectomeGain.Proofs.Crossing
public import ConnectomeGain.Proofs.Sandwich
public import ConnectomeGain.Proofs.Abscissa
public import ConnectomeGain.Proofs.Rayleigh
public import ConnectomeGain.Proofs.Cycles
public import ConnectomeGain.Proofs.Sensitivity
public import ConnectomeGain.Proofs.Clarke
public import ConnectomeGain.Proofs.Incremental
public import ConnectomeGain.Proofs.StabilityRadius
public import ConnectomeGain.Proofs.Equilibrium
public import ConnectomeGain.Proofs.JointGain
public import ConnectomeGain.Proofs.Existence

/-!
# The paper's claims

One theorem per formalized claim of Section 2 of the paper (Theorems 1–4 and Corollary 1),
named by the paper's numbering. Neurons are indexed by an arbitrary finite type `ι`.

Floating-point (IEEE-754) arithmetic is not formalized: in Theorem 1(5) and Corollary 1 the
conclusions of Higham's backward-error analysis of Cholesky factorization and of the
matrix-formation rounding analysis enter as explicit hypotheses on the computed matrices, and the
rows prove the exact real-arithmetic deductions that turn them into certified bounds. No other
outside result is assumed: the weak Perron–Frobenius theorem, the related positive-resolvent
argument and Wielandt's theorem, used in Theorems 1(1), 1(6), 2(2) and 4(1), are proved in this
library.
-/

@[expose] public section

open Matrix Filter Topology Polynomial

namespace ConnectomeGain

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Theorem 1 -/

/-- Theorem 1(1), equation (5): the universal contraction sandwich
`α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)` for every real matrix `W`. -/
theorem thm1_1_sandwich [Nonempty ι] (W : Matrix ι ι ℝ) :
    specAbs W ≤ muDiag W ∧ muDiag W ≤ muNorm W ∧ muNorm W ≤ specRad (absMat W) :=
  thm1_1_sandwich_proof W

/-- Theorem 1(1): Dale column-sign flips leave `ν̂_D` invariant:
`ν̂_D(W diag(s)) = ν̂_D(W)` for every sign vector `s ∈ {±1}^N`. -/
theorem thm1_1_dale_invariance (W : Matrix ι ι ℝ) (d : ι → ℝ) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    nuHat d (W * diagonal s) = nuHat d W :=
  thm1_1_dale_invariance_proof W d s hs

/-- Theorem 1(1): `μ_{2,diag}` is sign-sensitive and separates from `μ_{norm,diag}`:
for `W = -c I` with `c > 0`, `μ_{2,diag}(W) = -c` while `μ_{norm,diag}(W) = c`. -/
theorem thm1_1_example [Nonempty ι] (c : ℝ) (hc : 0 < c) :
    muDiag (-(c • (1 : Matrix ι ι ℝ))) = -c ∧ muNorm (-(c • (1 : Matrix ι ι ℝ))) = c :=
  thm1_1_example_proof c hc

/-- Theorem 1(2): scale-free invariance. For `c > 0`, `μ_{2,diag}(cW) = c μ_{2,diag}(W)` and
`α_max(cW) = c α_max(W)`; hence ratios `μ_{2,diag}(W₁)/μ_{2,diag}(W₂)` (when the denominator is
nonzero) do not depend on `c`. -/
theorem thm1_2_scale (W : Matrix ι ι ℝ) (W₂ : Matrix κ κ ℝ) (c : ℝ) (hc : 0 < c) :
    muDiag (c • W) = c * muDiag W ∧ specAbs (c • W) = c * specAbs W ∧
      muDiag (c • W) / muDiag (c • W₂) = muDiag W / muDiag W₂ :=
  thm1_2_scale_proof W W₂ c hc

/-- Theorem 1(3), the equivalence in its hypothesis: for `g > 0`, `g μ_{2,diag}(W) < 1` iff some
positive diagonal `D` has `g μ̂_D(W) < 1`. -/
theorem thm1_3_equiv [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) :
    g * muDiag W < 1 ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * muHat d W < 1 :=
  thm1_3_equiv_proof W g hg

/-- Theorem 1(3): if `g μ_{2,diag}(W) < 1`, then for every constant input `I`, every `T ≻ 0` and
every `φ` obeying (2), system (1) has a unique equilibrium `x*`, and `x*` is globally
exponentially stable: `‖x(t) - x*‖₂ ≤ C e^{-κ t} ‖x(0) - x*‖₂` for every solution, with
constants `C, κ > 0` independent of `x(0)`. -/
theorem thm1_3_ges [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (hμ : g * muDiag W < 1)
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (φ : ι → ℝ → ℝ) (hφ : SlopeBounded g φ) (I : ι → ℝ) :
    (∃! xs : ι → ℝ, IsEquilibrium W φ I xs) ∧
      ∀ xs : ι → ℝ, IsEquilibrium W φ I xs →
        ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → ι → ℝ, IsSolution τ W φ (fun _ => I) x →
          ∀ t : ℝ, 0 ≤ t → nrm2 (x t - xs) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - xs) :=
  thm1_3_ges_proof W g hg hμ τ hτ φ hφ I

/-- Theorem 1(4)(a): for linear dynamics `φ(x) = g x` and any common time-varying drive `I(t)`,
`g μ_{2,diag}(W) < 1` gives global exponential incremental contraction for every `T ≻ 0`. -/
theorem thm1_4a_linear_incremental [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (hμ : g * muDiag W < 1) (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (I : ℝ → ι → ℝ) (x y : ℝ → ι → ℝ),
      IsSolution τ W (fun _ s => g * s) I x → IsSolution τ W (fun _ s => g * s) I y →
        ∀ t : ℝ, 0 ≤ t → nrm2 (x t - y t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - y 0) :=
  thm1_4a_linear_incremental_proof W g hg hμ τ hτ

/-- Theorem 1(4)(b): `g μ_{norm,diag}(W) < 1` gives a positive diagonal `D` with
`g ν̂_D(W) < 1`; for any such `D`, every `T ≻ 0`, every `φ` obeying (2) and any common drive
`I(t)`, two solutions contract exponentially in `‖D T^{1/2} (x(t) - x̃(t))‖₂`. -/
theorem thm1_4b_nonlinear_incremental [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
    (g * muNorm W < 1 → ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * nuHat d W < 1) ∧
      ∀ d : ι → ℝ, (∀ i, 0 < d i) → g * nuHat d W < 1 →
        ∃ κ : ℝ, 0 < κ ∧ ∀ (φ : ι → ℝ → ℝ), SlopeBounded g φ →
          ∀ (I : ℝ → ι → ℝ) (x y : ℝ → ι → ℝ), IsSolution τ W φ I x → IsSolution τ W φ I y →
            ∀ t : ℝ, 0 ≤ t →
              nrm2 (fun i => d i * Real.sqrt (τ i) * (x t i - y t i)) ≤
                Real.exp (-κ * t) * nrm2 (fun i => d i * Real.sqrt (τ i) * (x 0 i - y 0 i)) :=
  thm1_4b_nonlinear_incremental_proof W g hg τ hτ

/-- Theorem 1(5), Clarke subgradient: for `D = diag(e^x)` and a unit top eigenvector `v` of
`H(D)`, the vector `v ⊙ ((D W D⁻¹) v - (D W D⁻¹)ᵀ v)` is a Clarke subgradient of
`x ↦ μ̂_{diag(e^x)}(W)` at `x`. -/
theorem thm1_5_clarke_subgradient [Nonempty ι] (W : Matrix ι ι ℝ) (x v : ι → ℝ)
    (hv : v ⬝ᵥ v = 1)
    (htop : symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v =
      muHat (fun i => Real.exp (x i)) W • v) :
    IsClarkeSubgradient (fun y : ι → ℝ => muHat (fun i => Real.exp (y i)) W) x
      (fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
        ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)) :=
  thm1_5_clarke_subgradient_proof W x v hv htop

/-- Theorem 1(5), full Clarke subdifferential: the Clarke subdifferential of
`x ↦ μ̂_{diag(e^x)}(W)` at `x` is the convex hull of the vectors `v ⊙ (W_D v - W_Dᵀ v)` over unit
top eigenvectors `v` of `H(D)`, `D = diag(e^x)`. -/
theorem thm1_5_clarke_full [Nonempty ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    {ξ | IsClarkeSubgradient (fun y : ι → ℝ => muHat (fun i => Real.exp (y i)) W) x ξ} =
      convexHull ℝ {ξ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
        symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v =
          muHat (fun i => Real.exp (x i)) W • v ∧
        ξ = fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
          ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)} :=
  thm1_5_clarke_full_proof W x

/-- Theorem 1(5), exact Cholesky criterion: `μ_{2,diag}(W) ≤ μ̂_D(W)`, and `μ̂_D(W) < μ` iff
`μ I - H(D) = L Lᵀ` for a lower-triangular `L` with strictly positive diagonal pivots. -/
theorem thm1_5_cholesky_exact [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (μ : ℝ) :
    muDiag W ≤ muHat d W ∧
      (muHat d W < μ ↔ ∃ L : Matrix ι ι ℝ, IsPosCholFactor L ∧
        μ • (1 : Matrix ι ι ℝ) - symPart (scaled d W) = L * Lᵀ) :=
  thm1_5_cholesky_exact_proof W d hd μ

/-- Theorem 1(5), equation (6), the certificate's real-arithmetic step: let `Â₀` be the computed
matrix for `μ₀ I - H(D)` with `|yᵀ(Â₀ - (μ₀ I - H(D)))y| ≤ ε_H ‖y‖²` (the matrix-formation and
diagonal-subtraction rounding bound) and let the computed Cholesky factor `L̂` (lower triangular,
strictly positive pivots) satisfy `L̂ L̂ᵀ = Â₀ + ΔA` with `|yᵀ ΔA y| ≤ γ ‖L̂‖_F² ‖y‖²` (Higham's
backward-error bound). Then every `U ≥ μ₀ + γ ‖L̂‖_F² + ε_H` (outward rounding) satisfies
`μ_{2,diag}(W) ≤ μ̂_D(W) < U`. -/
theorem thm1_5_float_certificate [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (μ₀ γ εH U : ℝ) (L A₀ ΔA : Matrix ι ι ℝ) (hL : IsPosCholFactor L)
    (hfact : L * Lᵀ = A₀ + ΔA) (hΔ : QFBound ΔA (γ * frobSq L))
    (hform : QFBound (A₀ - (μ₀ • (1 : Matrix ι ι ℝ) - symPart (scaled d W))) εH)
    (hU : μ₀ + γ * frobSq L + εH ≤ U) :
    muDiag W ≤ muHat d W ∧ muHat d W < U :=
  thm1_5_float_certificate_proof W d hd μ₀ γ εH U L A₀ ΔA hL hfact hΔ hform hU

/-- Theorem 1(5), Ritz values: for a symmetric `H`, a unit vector `v` and any `λ̂`, some eigenvalue
`λ_k` of `H` has `|λ_k - λ̂| ≤ ‖H v - λ̂ v‖₂`; and a Ritz value `λ̂ = vᵀ H v` satisfies
`λ̂ ≤ λ_max(H)`. -/
theorem thm1_5_ritz [Nonempty ι] (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1)
    (lh : ℝ) :
    (∃ μ ∈ spectrum ℝ H, |μ - lh| ≤ nrm2 (H *ᵥ v - lh • v)) ∧
      (lh = v ⬝ᵥ (H *ᵥ v) → lh ≤ rayleighMax H) :=
  thm1_5_ritz_proof H hH v hv lh

/-- Theorem 1(6), equation (8): the principal-subgraph saturation floor
`F(W) ≤ 𝓗(W) ≤ μ_{2,diag}(W) ≤ U` for any upper bound `U ≥ μ_{2,diag}(W)`, where `E` is a set
of neurons with `W_EE ≥ 0` (the excitatory block of a Dale partition) and `Inh` any set (the
inhibitory block). -/
theorem thm1_6_floor [Nonempty ι] (W : Matrix ι ι ℝ) (E Inh : Finset ι)
    (hE : ∀ i ∈ E, ∀ j ∈ E, 0 ≤ W i j) (U : ℝ) (hU : muDiag W ≤ U) :
    floorF W E Inh ≤ hFloor W ∧ hFloor W ≤ muDiag W ∧ muDiag W ≤ U :=
  thm1_6_floor_proof W E Inh hE U hU

/-- Theorem 1(6), the linear witness: for a maximizing set `S` (`α_max(W_SS) = 𝓗(W)`) the
activations `φ_i(s) = g s` (`i ∈ S`), `φ_j ≡ 0` (`j ∉ S`) obey (2), and the linear system
`ẋ = (-I + W diag(g 1_S)) x` has an eigenvalue with real part `-1 + g 𝓗(W)`; when `𝓗(W) > 0`
this is strictly unstable for `g > 1/𝓗(W)` and a nondecaying mode at `g = 1/𝓗(W)`. -/
theorem thm1_6_witness [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (S : Finset ι)
    (hS : S.Nonempty) (hmax : specAbs (subMat W S) = hFloor W) :
    SlopeBounded g (fun i s => if i ∈ S then g * s else 0) ∧
      ∃ z ∈ spectrum ℂ (cplx (-1 + W * diagonal (fun i => if i ∈ S then g else 0))),
        z.re = -1 + g * hFloor W :=
  thm1_6_witness_proof W g hg S hS hmax

/-- Theorem 1(6), the obstruction: if `𝓗(W) > 0` and `g ≥ 1/𝓗(W)`, some activation obeying (2)
(with `T = I`, `I = 0`) makes system (1) not globally asymptotically stable: no point attracts
every solution. -/
theorem thm1_6_no_gas [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hH : 0 < hFloor W)
    (hg : 1 / hFloor W ≤ g) :
    ∃ φ : ι → ℝ → ℝ, SlopeBounded g φ ∧
      ¬ ∃ xs : ι → ℝ, ∀ x : ℝ → ι → ℝ, IsSolution (fun _ => 1) W φ (fun _ => 0) x →
        Tendsto x atTop (𝓝 xs) :=
  thm1_6_no_gas_proof W g hH hg

/-! ## Corollary 1 -/

/-- Corollary 1, equation (11), the certificate's real-arithmetic step. `A_D = D W D⁻¹`,
`P_D` symmetric. (i) The computed factor `L̂_P` of `B̂_P ≈ P_D - λ₀ I` (rounding bound `e_P`,
Higham bound `γ₁ ‖L̂_P‖_F²`) and `0 < λ_cert ≤ λ₀ - γ₁ ‖L̂_P‖_F² - e_P`; (ii) the computed
factor `R̂` of `M̂₀ ≈ μ₀ P_D - (P_D A_D + A_Dᵀ P_D)/2` (rounding bound `ε_M`, Higham bound
`γ₂ ‖R̂‖_F²`), and `U_L ≥ μ₀ + (γ₂ ‖R̂‖_F² + ε_M)/λ_cert`. Then `P = D P_D D ≻ 0`,
`U_L P_D - (P_D A_D + A_Dᵀ P_D)/2 ≻ 0`, `α_max(W) < U_L`, and for uniform `T = τ I` the linear
dynamics `τ ż = (-I + g W) z` are globally exponentially stable with Lyapunov function
`zᵀ P z / 2` for every `g ∈ (0, 1/U_L]` (every `g > 0` when `U_L ≤ 0`). -/
theorem cor1_pencil_certificate [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (PD : Matrix ι ι ℝ) (hPD : PDᵀ = PD)
    (lam0 μ₀ γ₁ γ₂ eP εM lamc UL : ℝ) (LP BP ΔP R M₀ ΔM : Matrix ι ι ℝ)
    (hLP : IsPosCholFactor LP) (hfP : LP * LPᵀ = BP + ΔP) (hΔP : QFBound ΔP (γ₁ * frobSq LP))
    (hBP : QFBound (BP - (PD - lam0 • (1 : Matrix ι ι ℝ))) eP)
    (hlamc : lamc ≤ lam0 - γ₁ * frobSq LP - eP) (hlamc0 : 0 < lamc)
    (hR : IsPosCholFactor R) (hfR : R * Rᵀ = M₀ + ΔM) (hΔM : QFBound ΔM (γ₂ * frobSq R))
    (hM : QFBound (M₀ - (μ₀ • PD -
      (1 / 2 : ℝ) • (PD * scaled d W + (scaled d W)ᵀ * PD))) εM)
    (hUL : μ₀ + (γ₂ * frobSq R + εM) / lamc ≤ UL) :
    (diagonal d * PD * diagonal d).PosDef ∧
      (∀ y : ι → ℝ, y ≠ 0 →
        0 < y ⬝ᵥ ((UL • PD - (1 / 2 : ℝ) • (PD * scaled d W + (scaled d W)ᵀ * PD)) *ᵥ y)) ∧
      specAbs W < UL ∧
      ∀ g τ : ℝ, 0 < g → 0 < τ → (0 < UL → g ≤ 1 / UL) →
        (∀ z : ι → ℝ, z ≠ 0 →
          z ⬝ᵥ ((diagonal d * PD * diagonal d * (-1 + g • W)) *ᵥ z) < 0) ∧
        ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → ι → ℝ,
          IsSolution (fun _ => τ) W (fun _ s => g * s) (fun _ => 0) x →
            ∀ t : ℝ, 0 ≤ t → nrm2 (x t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0) :=
  cor1_pencil_certificate_proof W d hd PD hPD lam0 μ₀ γ₁ γ₂ eP εM lamc UL LP BP ΔP R M₀ ΔM hLP hfP hΔP hBP hlamc hlamc0 hR hfR hΔM hM hUL

/-! ## Theorem 2 -/

/-- Theorem 2(1): `χ_EI(W) ≤ 1` and `χ_EI(cW) = χ_EI(W)` for `c > 0` (when `ρ(|W|) > 0`). -/
theorem thm2_1_chi (W : Matrix ι ι ℝ) (hρ : 0 < specRad (absMat W)) :
    chiEI W ≤ 1 ∧ ∀ c : ℝ, 0 < c → chiEI (c • W) = chiEI W :=
  thm2_1_chi_proof W hρ

/-- Theorem 2(2), first equivalence: if `|W|` is irreducible and `ρ(|W|) > 0`, then
`χ_EI(W) = 1` iff `Σ W Σ = |W|` for a diagonal sign matrix `Σ`. -/
theorem thm2_2_wielandt (W : Matrix ι ι ℝ) (hirr : (absMat W).IsIrreducible)
    (hρ : 0 < specRad (absMat W)) :
    chiEI W = 1 ↔ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j| :=
  thm2_2_wielandt_proof W hirr hρ

/-- Theorem 2(2), cycle form (Harary): if `|W|` is irreducible, `Σ W Σ = |W|` for a diagonal
sign matrix `Σ` iff every directed cycle of `W` has positive edge-sign product. -/
theorem thm2_2_cycles (W : Matrix ι ι ℝ) (hirr : (absMat W).IsIrreducible) :
    (∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j|) ↔
      ∀ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k) :=
  thm2_2_cycles_proof W hirr

/-- Theorem 2(2), Dale form: for `W = A diag(s)` with `A ≥ 0` and `s ∈ {±1}^N`, a directed
cycle has positive edge-sign product iff it contains an even number of inhibitory neurons. -/
theorem thm2_2_dale_cycle (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (m : ℕ) (c : Fin (m + 1) → ι)
    (hc : IsDirCycle (A * diagonal s) c) :
    0 < ∏ k, (A * diagonal s) (c (k + 1)) (c k) ↔
      Even (Finset.univ.filter (fun k => s (c k) = -1)).card :=
  thm2_2_dale_cycle_proof A hA s hs m c hc

/-- Theorem 2(2), Dale statement: for an irreducible Dale matrix `W = A diag(s)` with
`ρ(|W|) > 0`, `χ_EI(W) = 1` iff every directed cycle contains an even number of inhibitory
neurons. -/
theorem thm2_2_dale_chi (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (hirr : (absMat (A * diagonal s)).IsIrreducible)
    (hρ : 0 < specRad (absMat (A * diagonal s))) :
    chiEI (A * diagonal s) = 1 ↔ ∀ (m : ℕ) (c : Fin (m + 1) → ι),
      IsDirCycle (A * diagonal s) c → Even (Finset.univ.filter (fun k => s (c k) = -1)).card :=
  thm2_2_dale_chi_proof A hA s hs hirr hρ

/-- Theorem 2(2), reducible graphs: if `ρ(|W|) > 0` and `χ_EI(W) < 1`, every Perron-dominant
strongly connected component `C` (`ρ(|W_CC|) = ρ(|W|)`) contains a directed cycle with negative
edge-sign product. -/
theorem thm2_2_reducible (W : Matrix ι ι ℝ) (hρ : 0 < specRad (absMat W)) (hχ : chiEI W < 1)
    (C : Finset ι) (hC : IsSCC W C)
    (hdom : specRad (absMat (subMat W C)) = specRad (absMat W)) :
    ∃ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c ∧ (∀ k, c k ∈ C) ∧
      ∏ k, W (c (k + 1)) (c k) < 0 :=
  thm2_2_reducible_proof W hρ hχ C hC hdom

/-- Theorem 2(3)(a): static singularity invariance:
`det(T⁻¹(-I + gW)) = (∏ τ_i⁻¹) det(-I + gW)`, and `det(-I + gW) = 0` iff `1/g` is a real
eigenvalue of `W`; so the static singularity set does not depend on `T`. -/
theorem thm2_3a_static (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) :
    (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W)).det = (∏ i, (τ i)⁻¹) * (-1 + g • W).det ∧
      ((-1 + g • W).det = 0 ↔ g⁻¹ ∈ spectrum ℝ W) :=
  thm2_3a_static_proof W g hg τ hτ

/-- Theorem 2(3)(a), the parenthetical remark: heterogeneous time constants can induce an
oscillatory crossing (a pure imaginary pair `±iω`, `ω ≠ 0`) of `T⁻¹(-I + gW)` at some
`g < 1/α_max(W)`. -/
theorem thm2_3a_heterogeneous_example :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → ℝ) (g ω : ℝ), (∀ i, 0 < τ i) ∧
      0 < specAbs W ∧ 0 < g ∧ g < 1 / specAbs W ∧ ω ≠ 0 ∧
      Complex.I * ω ∈ spectrum ℂ (cplx (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W))) :=
  thm2_3a_heterogeneous_example_proof

/-- Theorem 2(3)(b): the uniform-`τ` linear crossing classification for `τ ż = (-I + gW) z`.
Class I: `α_max(W) ≤ 0` is linearly stable for all `g > 0`. Class II: if `α_max(W) > 0` is a
simple real eigenvalue and every other eigenvalue has smaller real part, the system is stable
for `0 < g < 1/α_max(W)` and at `g = 1/α_max(W)` has a simple zero eigenvalue with all other
eigenvalues in the open left half-plane. Class III: if `α_max(W) ± iω` (`ω > 0`) is a simple
conjugate pair and every other eigenvalue has smaller real part, the system is stable for
`0 < g < 1/α_max(W)` and at `g = 1/α_max(W)` has the simple pure imaginary pair
`± iω/(τ α_max(W))`, all other eigenvalues in the open left half-plane. -/
theorem thm2_3b_classes (W : Matrix ι ι ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (specAbs W ≤ 0 → ∀ g : ℝ, 0 < g → IsHurwitz (τ⁻¹ • (-1 + g • W))) ∧
    (0 < specAbs W → (specAbs W : ℂ) ∈ spectrum ℂ (cplx W) →
      rootMultiplicity (specAbs W : ℂ) (cplx W).charpoly = 1 →
      (∀ z ∈ spectrum ℂ (cplx W), z ≠ (specAbs W : ℂ) → z.re < specAbs W) →
      (∀ g : ℝ, 0 < g → g < (specAbs W)⁻¹ → IsHurwitz (τ⁻¹ • (-1 + g • W))) ∧
      (0 : ℂ) ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
      rootMultiplicity (0 : ℂ) (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
      ∀ z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))), z ≠ 0 → z.re < 0) ∧
    (∀ ω : ℝ, 0 < ω → 0 < specAbs W →
      ((specAbs W : ℂ) + ω * Complex.I) ∈ spectrum ℂ (cplx W) →
      rootMultiplicity ((specAbs W : ℂ) + ω * Complex.I) (cplx W).charpoly = 1 →
      (∀ z ∈ spectrum ℂ (cplx W), z ≠ (specAbs W : ℂ) + ω * Complex.I →
        z ≠ (specAbs W : ℂ) - ω * Complex.I → z.re < specAbs W) →
      (∀ g : ℝ, 0 < g → g < (specAbs W)⁻¹ → IsHurwitz (τ⁻¹ • (-1 + g • W))) ∧
      ((ω / (τ * specAbs W) : ℝ) * Complex.I) ∈
        spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
      (-(ω / (τ * specAbs W) : ℝ) * Complex.I) ∈
        spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
      rootMultiplicity ((ω / (τ * specAbs W) : ℝ) * Complex.I)
        (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
      rootMultiplicity (-(ω / (τ * specAbs W) : ℝ) * Complex.I)
        (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
      ∀ z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))),
        z ≠ (ω / (τ * specAbs W) : ℝ) * Complex.I →
        z ≠ -(ω / (τ * specAbs W) : ℝ) * Complex.I → z.re < 0) :=
  thm2_3b_classes_proof W τ hτ

/-! ## Theorem 3 -/

/-- Theorem 3(1), equation (12): first-order eigenvalue drift and post/pre-synaptic equivalence.
Let `W v = λ₁ v`, `Wᵀ u = λ₁ u`, `uᵀ v ≠ 0`. Along any differentiable eigenpair branch
`(λ(ε), v(ε))` through `(λ₁, v)` of the post-synaptic family `diag(1 + ε eᵢ) W`, or of the
pre-synaptic family `W diag(1 + ε eᵢ)`, `λ'(0) = λ₁ uᵢ vᵢ/(uᵀ v)`; and these sensitivities sum to
`λ₁` (the conservation identity; its real part is `∑ᵢ ∂α_max/∂gᵢ = α_max(W)` when
`Re λ₁ = α_max(W)`). The existence of a differentiable branch for a simple eigenvalue
(eigenvalue perturbation theory) is part of the hypotheses. -/
theorem thm3_1_sensitivity (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
    (hv : cplx W *ᵥ v = lam1 • v) (hu : (cplx W)ᵀ *ᵥ u = lam1 • u) (huv : u ⬝ᵥ v ≠ 0) :
    (∀ (i : ι) (lam : ℝ → ℂ) (vec : ℝ → ι → ℂ) (lam' : ℂ) (vec' : ι → ℂ),
      HasDerivAt lam lam' 0 → HasDerivAt vec vec' 0 → lam 0 = lam1 → vec 0 = v →
      (∀ᶠ ε in 𝓝 (0 : ℝ),
        cplx (diagonal ((1 : ι → ℝ) + ε • Pi.single i 1) * W) *ᵥ vec ε = lam ε • vec ε) →
      lam' = lam1 * u i * v i / (u ⬝ᵥ v)) ∧
    (∀ (i : ι) (lam : ℝ → ℂ) (vec : ℝ → ι → ℂ) (lam' : ℂ) (vec' : ι → ℂ),
      HasDerivAt lam lam' 0 → HasDerivAt vec vec' 0 → lam 0 = lam1 → vec 0 = v →
      (∀ᶠ ε in 𝓝 (0 : ℝ),
        cplx (W * diagonal ((1 : ι → ℝ) + ε • Pi.single i 1)) *ᵥ vec ε = lam ε • vec ε) →
      lam' = lam1 * u i * v i / (u ⬝ᵥ v)) ∧
    ∑ i, lam1 * u i * v i / (u ⬝ᵥ v) = lam1 ∧
    (lam1.re = specAbs W → ∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re = specAbs W) :=
  thm3_1_sensitivity_proof W lam1 v u hv hu huv

/-- Theorem 3(1), differentiability of `α_max`: if `λ₁` is a simple eigenvalue with
`Re λ₁ = α_max(W)` and every eigenvalue other than `λ₁, λ̄₁` has smaller real part, then
`ε ↦ α_max(diag(1 + ε eᵢ) W)` and `ε ↦ α_max(W diag(1 + ε eᵢ))` are differentiable at `0`
with derivative `Re(λ₁ uᵢ vᵢ/(uᵀ v))`. -/
theorem thm3_1_alpha_differentiable (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
    (hv : cplx W *ᵥ v = lam1 • v) (hv0 : v ≠ 0) (hu : (cplx W)ᵀ *ᵥ u = lam1 • u)
    (huv : u ⬝ᵥ v ≠ 0) (hlead : lam1.re = specAbs W)
    (hsimple : rootMultiplicity lam1 (cplx W).charpoly = 1)
    (hgap : ∀ z ∈ spectrum ℂ (cplx W), z ≠ lam1 → z ≠ (starRingEnd ℂ) lam1 → z.re < lam1.re)
    (i : ι) :
    HasDerivAt (fun ε : ℝ => specAbs (diagonal ((1 : ι → ℝ) + ε • Pi.single i 1) * W))
        (lam1 * u i * v i / (u ⬝ᵥ v)).re 0 ∧
      HasDerivAt (fun ε : ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + ε • Pi.single i 1)))
        (lam1 * u i * v i / (u ⬝ᵥ v)).re 0 :=
  thm3_1_alpha_differentiable_proof W lam1 v u hv hv0 hu huv hlead hsimple hgap i

/-- Theorem 3(1), joint differentiability: under the hypotheses of
`thm3_1_alpha_differentiable`, `δg ↦ α_max(diag(1 + δg) W)` and `δα ↦ α_max(W diag(1 + δα))` are
(Fréchet) differentiable at `0` with derivative `δ ↦ ∑ᵢ δᵢ Re(λ₁ uᵢ vᵢ/(uᵀ v))`. -/
theorem thm3_1_alpha_frechet (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
    (hv : cplx W *ᵥ v = lam1 • v) (hv0 : v ≠ 0) (hu : (cplx W)ᵀ *ᵥ u = lam1 • u)
    (huv : u ⬝ᵥ v ≠ 0) (hlead : lam1.re = specAbs W)
    (hsimple : rootMultiplicity lam1 (cplx W).charpoly = 1)
    (hgap : ∀ z ∈ spectrum ℂ (cplx W), z ≠ lam1 → z ≠ (starRingEnd ℂ) lam1 → z.re < lam1.re) :
    HasFDerivAt (fun δ : ι → ℝ => specAbs (diagonal ((1 : ι → ℝ) + δ) * W))
        (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
        0 ∧
      HasFDerivAt (fun δ : ι → ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + δ)))
        (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
        0 :=
  thm3_1_alpha_frechet_proof W lam1 v u hv hv0 hu huv hlead hsimple hgap

/-- Theorem 3(2): the first-order sparse `k`-neuron bound. If `aᵢ` are the first-order
sensitivities `∂α_max/∂gᵢ`, then any perturbation of at most `k` neurons with
`|δgᵢ| ≤ δ_max` changes `α_max`, to first order, by at most `δ_max` times the sum of the `k`
largest `|aᵢ|`. -/
theorem thm3_2_sparse (a δ : ι → ℝ) (δmax : ℝ) (hδmax : 0 ≤ δmax) (k : ℕ) (S : Finset ι)
    (hS : S.card ≤ k) (hδ : ∀ i ∈ S, |δ i| ≤ δmax) :
    |∑ i ∈ S, δ i * a i| ≤ δmax * topKSum (fun i => |a i|) k :=
  thm3_2_sparse_proof a δ δmax hδmax k S hS hδ

/-- Theorem 3(3)(a): with `-I + gW` Hurwitz (uniform `τ = 1`) and `M(iω) = gW((1+iω)I - gW)⁻¹`,
a real diagonal `Δ` puts `iω` in the spectrum of `-I + g(I+Δ)W` iff `det(I - Δ M(iω)) = 0`, and
in the spectrum of `-I + gW(I+Δ)` iff `det(I - M(iω)Δ) = 0`, the two determinants being equal;
the minimal `L_∞` destabilization amplitude is `δg_crit = 1/sup_ω μ_{𝒟_ℝ}(M(iω))`; and
`μ_{𝒟_ℝ}(M) ≤ μ_{norm,diag}(M)`. -/
theorem thm3_3a_radius (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (hH : IsHurwitz (-1 + g • W)) :
    (∀ (δ : ι → ℝ) (ω : ℝ),
      (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W))) ↔
        (1 - diagC δ * resolventM g W ω).det = 0) ∧
      (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • (W * (1 + diagonal δ)))) ↔
        (1 - resolventM g W ω * diagC δ).det = 0) ∧
      (1 - diagC δ * resolventM g W ω).det = (1 - resolventM g W ω * diagC δ).det) ∧
    destabAmp g W = (⨆ ω : ℝ, ssvReal (resolventM g W ω))⁻¹ ∧
    ∀ ω : ℝ, ssvReal (resolventM g W ω) ≤ ENNReal.ofReal (muNormC (resolventM g W ω)) :=
  thm3_3a_radius_proof W g hg hH

/-- Theorem 3(3)(a), the destabilization reading: when `-I + gW` is Hurwitz, the infimum of
`‖Δ‖_∞` over the `Δ` giving an imaginary-axis eigenvalue equals the infimum of `‖Δ‖_∞`
(`Δ = diag(δ)` real) over the `Δ` for which `-I + g(I + Δ)W` is not Hurwitz (in `[0, ∞]`). -/
theorem thm3_3a_destabilization (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (hH : IsHurwitz (-1 + g • W)) :
    destabAmp g W =
      ⨅ (δ : ι → ℝ) (_ : ¬ IsHurwitz (-1 + g • ((1 + diagonal δ) * W))), linf δ :=
  thm3_3a_destabilization_proof W g hg hH

/-- Theorem 3(3)(b), equation (13): with `-I + gW` Hurwitz and `M(0) = gW(I - gW)⁻¹`, a gain
perturbation `Δ` supported on a set `S` gives a static singularity
`det(-I + g(I+Δ)W) = 0` iff `det(I_k - Δ_S M_SS(0)) = 0`. For a single neuron `i`, the root is
`δ M_ii(0) = 1` (so `δ* = 1/M_ii(0)` when `M_ii(0) > 0`). For a uniform boost `δ > 0` on `S`,
`δ` is a root iff `1/δ` is a real eigenvalue of `M_SS(0)`, and the least positive root is
`1/λ⁺_max(M_SS(0))` when `M_SS(0)` has a positive real eigenvalue. -/
theorem thm3_3b_rank_k (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (hH : IsHurwitz (-1 + g • W)) :
    (∀ (S : Finset ι) (δ : ι → ℝ), (∀ i, i ∉ S → δ i = 0) →
      ((-1 + g • ((1 + diagonal δ) * W)).det = 0 ↔
        (1 - diagonal (fun i : S => δ i) * subMat (resolventM0 g W) S).det = 0)) ∧
    (∀ (i : ι) (δ : ℝ),
      (-1 + g • ((1 + diagonal (Pi.single i δ)) * W)).det = 0 ↔ δ * resolventM0 g W i i = 1) ∧
    (∀ (S : Finset ι) (δ : ℝ), 0 < δ →
      ((-1 + g • ((1 + diagonal (fun i => if i ∈ S then δ else 0)) * W)).det = 0 ↔
        δ⁻¹ ∈ spectrum ℝ (subMat (resolventM0 g W) S))) ∧
    (∀ S : Finset ι, (∃ μ ∈ spectrum ℝ (subMat (resolventM0 g W) S), 0 < μ) →
      IsLeast {δ : ℝ | 0 < δ ∧
          (-1 + g • ((1 + diagonal (fun i => if i ∈ S then δ else 0)) * W)).det = 0}
        (sSup {μ : ℝ | μ ∈ spectrum ℝ (subMat (resolventM0 g W) S) ∧ 0 < μ})⁻¹) :=
  thm3_3b_rank_k_proof W g hg hH

/-! ## Section 3 -/

/-- Section 3 (larval connectome): the unsigned adjacency `|W|` gives an upper bound on the
signed diagonal contraction parameter, `μ̂_D(W) ≤ μ̂_D(|W|)` for every `D ≻ 0` and hence
`μ_{2,diag}(W) ≤ μ_{2,diag}(|W|)`. -/
theorem sec3_unsigned_upper_bound [Nonempty ι] (W : Matrix ι ι ℝ) :
    (∀ d : ι → ℝ, (∀ i, 0 < d i) → muHat d W ≤ muHat d (absMat W)) ∧
      muDiag W ≤ muDiag (absMat W) :=
  sec3_unsigned_upper_bound_proof W

/-! ## Theorem 4 -/

/-- Theorem 4(1): modular block-comparison stability. Modules are the fibres of `blk : ι → κ`;
`d` restricted to module `a` is its exported scaling `D_a`, `μ̂_a = μ̂_{D_a}(W_aa) < 1/g`,
`β_ab = ‖D_a W_ab D_b⁻¹‖₂`, and `C` is the Metzler comparison matrix (`C_aa = -(1/g - μ̂_a)`,
`C_ab = β_ab`). If `C` is Hurwitz, module weights `ω_a > 0` give
`D_glob = diag(√ω_a D_a)` with `μ̂_{D_glob}(W) < 1/g`, hence `μ_{2,diag}(W) < 1/g`. -/
theorem thm4_1_modular (W : Matrix ι ι ℝ) (blk : ι → κ) (g : ℝ) (hg : 0 < g) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (C : Matrix κ κ ℝ)
    (hmarg : ∀ a, muHat (fun i : {i // blk i = a} => d i)
      (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun i : {i // blk i = a} => (i : ι)))
        < g⁻¹)
    (hCdiag : ∀ a, C a a = -(g⁻¹ - muHat (fun i : {i // blk i = a} => d i)
      (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun i : {i // blk i = a} => (i : ι)))))
    (hCoff : ∀ a b, a ≠ b → C a b = opNorm2 (scaledRect (fun i : {i // blk i = a} => d i)
      (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun j : {j // blk j = b} => (j : ι)))
      (fun j : {j // blk j = b} => d j)))
    (hHur : IsHurwitz C) :
    ∃ ω : κ → ℝ, (∀ a, 0 < ω a) ∧
      muHat (fun i => Real.sqrt (ω (blk i)) * d i) W < g⁻¹ ∧ muDiag W < g⁻¹ :=
  thm4_1_modular_proof W blk g hg d hd C hmarg hCdiag hCoff hHur

/-- Theorem 4(2)(a), equation (14): conditional peripheral equilibrium leakage. For two
peripheral equilibria `x = W_PP φ(x) + W_PC u_C + I_P`, `x̃ = W_PP φ(x̃) + W_PC ũ_C + I_P` and a
fixed `D_P` with `g μ̂_{D_P}(W_PP) < 1`:
`‖D_P (φ(x) - φ(x̃))‖₂ ≤ g/(1 - g μ̂) ‖D_P W_PC Δu_C‖₂` and
`‖D_P (x - x̃)‖₂ ≤ (1 + g ν̂/(1 - g μ̂)) ‖D_P W_PC Δu_C‖₂`. -/
theorem thm4_2a_steady {P Cn : Type*} [Fintype P] [DecidableEq P] [Fintype Cn]
    (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ) (hg : 0 < g) (φ : P → ℝ → ℝ)
    (hφ : SlopeBounded g φ) (d : P → ℝ) (hd : ∀ i, 0 < d i) (hcontr : g * muHat d WPP < 1)
    (IP x y : P → ℝ) (uC vC : Cn → ℝ)
    (hx : x = WPP *ᵥ applyAct φ x + WPC *ᵥ uC + IP)
    (hy : y = WPP *ᵥ applyAct φ y + WPC *ᵥ vC + IP) :
    nrm2 (fun i => d i * (applyAct φ x i - applyAct φ y i)) ≤
        g / (1 - g * muHat d WPP) * nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i) ∧
      nrm2 (fun i => d i * (x i - y i)) ≤
        (1 + g * nuHat d WPP / (1 - g * muHat d WPP)) *
          nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i) :=
  thm4_2a_steady_proof WPP WPC g hg φ hφ d hd hcontr IP x y uC vC hx hy

/-- Theorem 4(2)(b), equation (15): dynamic input-to-state stability under time-varying central
forcing. For a fixed `D_P` with `g ν̂_{D_P}(W_PP) < 1`, two peripheral solutions with common
drive `I_P(t)` and central rates `u_C(t)`, `ũ_C(t)` satisfy
`limsup ‖D_P z_P(t)‖₂ ≤ √(τ_max/τ_min)/(1 - g ν̂) · limsup ‖D_P W_PC Δu_C(t)‖₂`
(in `[0, ∞]`; the right side is `∞` when `‖D_P W_PC Δu_C(t)‖₂` is unbounded on every tail). -/
theorem thm4_2b_dynamic {P Cn : Type*} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Cn]
    (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ) (hg : 0 < g) (φ : P → ℝ → ℝ)
    (hφ : SlopeBounded g φ) (d : P → ℝ) (hd : ∀ i, 0 < d i) (hν : g * nuHat d WPP < 1)
    (τ : P → ℝ) (hτ : ∀ i, 0 < τ i) (IP : ℝ → P → ℝ) (uC vC : ℝ → Cn → ℝ)
    (x y : ℝ → P → ℝ)
    (hx : IsSolution τ WPP φ (fun t => WPC *ᵥ uC t + IP t) x)
    (hy : IsSolution τ WPP φ (fun t => WPC *ᵥ vC t + IP t) y) :
    limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (x t i - y t i)))) atTop ≤
      ENNReal.ofReal (Real.sqrt ((⨆ i, τ i) / (⨅ i, τ i)) / (1 - g * nuHat d WPP)) *
        limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (WPC *ᵥ (uC t - vC t)) i)))
          atTop :=
  thm4_2b_dynamic_proof WPP WPC g hg φ hφ d hd hν τ hτ IP uC vC x y hx hy

end ConnectomeGain
