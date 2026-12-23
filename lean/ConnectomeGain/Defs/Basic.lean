-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Basic.ENNReal.Inv

/-!
# Definitions

Notation of Section 2 of the paper. Neurons are indexed by a finite type `ι`; a synaptic weight
matrix is `W : Matrix ι ι ℝ`, with `W i j` the weight from presynaptic neuron `j` to postsynaptic
neuron `i`. Vectors are functions `ι → ℝ`; the Euclidean norm is written out explicitly as
`nrm2 x = √(x ⬝ᵥ x)` (the default norm on functions in Lean is the sup norm, which is NOT used).

* `cplx W` — `W` viewed as a complex matrix; eigenvalues are complex eigenvalues.
* `specAbs W` — the spectral abscissa `α_max(W) = max {Re λ : λ ∈ σ(W)}`.
* `specRad W` — the spectral radius `ρ(W) = max {|λ| : λ ∈ σ(W)}`.
* `absMat W` — the entrywise modulus `|W|`.
* `scaled d W` — `D W D⁻¹` for `D = diag(d)`, entry `d i * W i j / d j`.
* `symPart M` — `(M + Mᵀ)/2`; `H(D) = symPart (scaled d W)`.
* `rayleighMax H` — `max {xᵀ H x : xᵀ x = 1}`, the largest eigenvalue of a symmetric `H`.
* `muHat d W` — `μ̂_D(W) = λ_max(H(D))`; `nuHat d W` — `ν̂_D(W) = ‖D W D⁻¹‖₂`.
* `muDiag W`, `muNorm W` — the infima of `μ̂_D(W)`, `ν̂_D(W)` over positive diagonal `D`.
* `SlopeBounded g φ` — condition (2): every `φ i` has difference quotients in `[0, g]`.
* `IsSolution τ W φ I x` — `x` is continuous and solves `T ẋ = -x + W φ(x) + I(t)` for `t ≥ 0`
  (right derivatives).
-/

@[expose] public section

open Matrix Filter Topology

namespace ConnectomeGain

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix viewed as a complex matrix. -/
noncomputable def cplx {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (fun x : ℝ => (x : ℂ))

/-- The spectral abscissa `α_max(W) = max {Re λ : λ ∈ σ(W)}` (complex eigenvalues). -/
noncomputable def specAbs (W : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z : ℂ => z.re) '' spectrum ℂ (cplx W))

/-- The spectral radius `ρ(W) = max {|λ| : λ ∈ σ(W)}` (complex eigenvalues). -/
noncomputable def specRad (W : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (cplx W))

/-- The entrywise modulus `|W|`. -/
def absMat {m n : Type*} (W : Matrix m n ℝ) : Matrix m n ℝ :=
  W.map (fun x => |x|)

/-- The Euclidean norm `‖x‖₂ = √(x ⬝ᵥ x)`. -/
noncomputable def nrm2 {m : Type*} [Fintype m] (x : m → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ x)

/-- The spectral norm `‖A‖₂ = max {‖A x‖₂ : ‖x‖₂ = 1}` of a real rectangular matrix. -/
noncomputable def opNorm2 {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sSup ((fun x : n → ℝ => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1})

/-- `D A D'⁻¹` for positive diagonal scalings `D = diag(d)`, `D' = diag(d')`:
entry `d i * A i j / d' j`. -/
noncomputable def scaledRect {m n : Type*} (d : m → ℝ) (A : Matrix m n ℝ) (d' : n → ℝ) :
    Matrix m n ℝ :=
  fun i j => d i * A i j / d' j

/-- `D W D⁻¹` for the positive diagonal scaling `D = diag(d)`: entry `d i * W i j / d j`. -/
noncomputable def scaled (d : ι → ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  scaledRect d W d

/-- The symmetric part `(M + Mᵀ)/2`. -/
noncomputable def symPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- `max {xᵀ H x : xᵀ x = 1}`; for symmetric `H` this is its largest eigenvalue `λ_max(H)`. -/
noncomputable def rayleighMax (H : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1})

/-- `μ̂_D(W) = λ_max(H(D))`, `H(D) = (D W D⁻¹ + (D W D⁻¹)ᵀ)/2`, equation (3). -/
noncomputable def muHat (d : ι → ℝ) (W : Matrix ι ι ℝ) : ℝ :=
  rayleighMax (symPart (scaled d W))

/-- `ν̂_D(W) = ‖D W D⁻¹‖₂`, equation (3). -/
noncomputable def nuHat (d : ι → ℝ) (W : Matrix ι ι ℝ) : ℝ :=
  opNorm2 (scaled d W)

/-- `μ_{2,diag}(W) = inf {μ̂_D(W) : D ≻ 0 diagonal}`, equation (4). -/
noncomputable def muDiag (W : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i})

/-- `μ_{norm,diag}(W) = inf {ν̂_D(W) : D ≻ 0 diagonal}`, equation (4). -/
noncomputable def muNorm (W : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun d => nuHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i})

/-- The principal submatrix `W_SS` on a set `S` of neurons. -/
def subMat (W : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  W.submatrix (fun i : S => (i : ι)) (fun i : S => (i : ι))

/-- `𝓗(W) = max {α_max(W_SS) : S nonempty}`, equation (7). -/
noncomputable def hFloor (W : Matrix ι ι ℝ) : ℝ :=
  sSup {r | ∃ S : Finset ι, S.Nonempty ∧ r = specAbs (subMat W S)}

/-- `F(W) = max (α_max(W), ρ(W_EE), α_max(W_II))`, equation (7), omitting an empty block. -/
noncomputable def floorF (W : Matrix ι ι ℝ) (E Inh : Finset ι) : ℝ :=
  sSup ({specAbs W} ∪ {r | E.Nonempty ∧ r = specRad (subMat W E)} ∪
    {r | Inh.Nonempty ∧ r = specAbs (subMat W Inh)})

/-- Condition (2): each `φ i` is monotone and `g`-Lipschitz, written as
`0 ≤ (φ_i(a) - φ_i(b))/(a - b) ≤ g` for all `a ≠ b`. -/
def SlopeBounded (g : ℝ) (φ : ι → ℝ → ℝ) : Prop :=
  ∀ i a b, a ≠ b → 0 ≤ (φ i a - φ i b) / (a - b) ∧ (φ i a - φ i b) / (a - b) ≤ g

/-- The vector `φ(x) = (φ_1(x_1), …, φ_N(x_N))`. -/
def applyAct (φ : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => φ i (x i)

/-- The right-hand side `T⁻¹(-x + W φ(x) + I)` of system (1), `T = diag(τ)`. -/
noncomputable def field (τ : ι → ℝ) (W : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (I x : ι → ℝ) :
    ι → ℝ :=
  fun i => (τ i)⁻¹ * (-x i + (W *ᵥ applyAct φ x) i + I i)

/-- `x` is a solution of system (1) on `[0, ∞)`: it is continuous on `[0, ∞)` and at every
`t ≥ 0` it has the right derivative `T⁻¹(-x(t) + W φ(x(t)) + I(t))`. (This covers every drive
`I` for which such solutions exist, e.g. continuous or right-continuous piecewise-continuous
drives; it does not cover almost-everywhere solutions for merely locally integrable drives.) -/
def IsSolution (τ : ι → ℝ) (W : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (I : ℝ → ι → ℝ)
    (x : ℝ → ι → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt x (field τ W φ (I t) (x t)) (Set.Ici t) t

/-- An equilibrium of system (1) with constant drive `I`: `x = W φ(x) + I`. -/
def IsEquilibrium (W : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (I x : ι → ℝ) : Prop :=
  x = W *ᵥ applyAct φ x + I

/-- A real matrix is Hurwitz: every complex eigenvalue has negative real part. -/
def IsHurwitz (A : Matrix ι ι ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (cplx A), z.re < 0

/-- The squared Frobenius norm `‖L‖_F² = Σ L_ij²`. -/
def frobSq (L : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, L i j ^ 2

/-- `L` is lower triangular with strictly positive diagonal (a Cholesky factor with strictly
positive pivots). -/
def IsPosCholFactor [LinearOrder ι] (L : Matrix ι ι ℝ) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧ ∀ i, 0 < L i i

/-- The quadratic form of `M` is bounded by `c ‖y‖²` in absolute value
(implied by the spectral-norm bound `‖M‖₂ ≤ c`). -/
def QFBound (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ y : ι → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ c * (y ⬝ᵥ y)

/-- Clarke's generalized directional derivative
`f°(x; v) = limsup_{y → x, t ↓ 0} (f(y + t v) - f(y))/t`, valued in `EReal`. -/
noncomputable def clarkeDirDeriv (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) : EReal :=
  limsup (fun p : (ι → ℝ) × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- `ξ` is a Clarke subgradient of `f` at `x`: `⟨ξ, v⟩ ≤ f°(x; v)` for every direction `v`. -/
def IsClarkeSubgradient (f : (ι → ℝ) → ℝ) (x ξ : ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, ((ξ ⬝ᵥ v : ℝ) : EReal) ≤ clarkeDirDeriv f x v

/-- The sign-cancellation ratio `χ_EI(W) = α_max(W) / ρ(|W|)`. -/
noncomputable def chiEI (W : Matrix ι ι ℝ) : ℝ :=
  specAbs W / specRad (absMat W)

/-- A directed cycle `c 0 → c 1 → ⋯ → c m → c 0` of distinct neurons in the graph of `W`;
the edge from `j` to `i` exists when `W i j ≠ 0`. -/
def IsDirCycle (W : Matrix ι ι ℝ) {m : ℕ} (c : Fin (m + 1) → ι) : Prop :=
  Function.Injective c ∧ ∀ k : Fin (m + 1), W (c (k + 1)) (c k) ≠ 0

/-- Neuron `j` is reachable from neuron `i` along edges of the graph of `W`
(an edge `a → b` when `W b a ≠ 0`). -/
def Reach (W : Matrix ι ι ℝ) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun a b => W b a ≠ 0) i j

/-- `C` is a strongly connected component of the graph of `W`. -/
def IsSCC (W : Matrix ι ι ℝ) (C : Finset ι) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, Reach W i j) ∧
    ∀ i ∈ C, ∀ j, Reach W i j → Reach W j i → j ∈ C

/-- The `L_∞` norm `max_i |δ_i|` of a real diagonal perturbation, in `ℝ≥0∞`. -/
noncomputable def linf (δ : ι → ℝ) : ENNReal :=
  ⨆ i, (‖δ i‖₊ : ENNReal)

/-- The real diagonal perturbation `Δ = diag(δ)` as a complex matrix. -/
noncomputable def diagC (δ : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i => (δ i : ℂ))

/-- The real structured singular value `μ_{𝒟_ℝ}(M) = (inf {‖Δ‖_∞ : Δ real diagonal,
det(I - Δ M) = 0})⁻¹`, in `ℝ≥0∞` (it is `0` when no such `Δ` exists). -/
noncomputable def ssvReal (M : Matrix ι ι ℂ) : ENNReal :=
  (⨅ (δ : ι → ℝ) (_ : (1 - diagC δ * M).det = 0), linf δ)⁻¹

/-- `M(iω) = g W ((1 + iω) I - g W)⁻¹` (uniform `τ = 1`). -/
noncomputable def resolventM (g : ℝ) (W : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℂ :=
  (g : ℂ) • cplx W * ((1 + Complex.I * ω) • (1 : Matrix ι ι ℂ) - (g : ℂ) • cplx W)⁻¹

/-- `M(0) = g W (I - g W)⁻¹` as a real matrix. -/
noncomputable def resolventM0 (g : ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  g • W * (1 - g • W)⁻¹

/-- The unrestricted real diagonal destabilization amplitude: the infimum of `‖Δ‖_∞`
(`Δ = diag(δ)`, any real `δ`) over the `Δ` for which `-I + g(I + Δ)W` has an eigenvalue `iω` on
the imaginary axis (`∞` if there is none). -/
noncomputable def destabAmp (g : ℝ) (W : Matrix ι ι ℝ) : ENNReal :=
  ⨅ (δ : ι → ℝ) (_ : ∃ ω : ℝ, Complex.I * ω ∈
      spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W)))), linf δ

/-- The complex spectral norm `‖A‖₂ = max {‖A x‖₂ : ‖x‖₂ = 1}` of a complex square matrix. -/
noncomputable def opNorm2C (A : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun x : ι → ℂ => Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2)) ''
    {x | ∑ i, ‖x i‖ ^ 2 = 1})

/-- `μ_{norm,diag}(M) = inf {‖D M D⁻¹‖₂ : D ≻ 0 real diagonal}` for a complex matrix `M`. -/
noncomputable def muNormC (M : Matrix ι ι ℂ) : ℝ :=
  sInf ((fun d : ι → ℝ => opNorm2C (fun i j => (d i : ℂ) * M i j / (d j : ℂ))) ''
    {d : ι → ℝ | ∀ i, 0 < d i})

/-- The sum of the `k` largest values of a nonnegative family `s` (the maximum of `∑_{i ∈ T} s i`
over sets `T` of at most `k` neurons). -/
noncomputable def topKSum (s : ι → ℝ) (k : ℕ) : ℝ :=
  sSup ((fun T : Finset ι => ∑ i ∈ T, s i) '' {T | T.card ≤ k})

end ConnectomeGain
