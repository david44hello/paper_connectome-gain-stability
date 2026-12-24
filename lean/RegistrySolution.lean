/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import ConnectomeGain

/-!
# Solution module

The proof of the statement of `RegistryChallenge.lean`. Every clause is a theorem of the library
`ConnectomeGain`.
-/

@[expose] public section

namespace ConnectomeGainTarget

open Matrix Filter Topology Polynomial
open scoped BigOperators

/-- **Theorems 1 to 4 and Corollary 1 of the paper, and the bound for `|W|` of Section 3.**

* **Theorem 1.** (1) `α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)`. (2) Homogeneity, and
  ratios of `μ_{2,diag}` for a nonzero denominator. (3) If `g μ_{2,diag}(W) < 1`, then for every
  constant drive there is one equilibrium, every initial state has a solution on `[0, ∞)`, and every
  solution converges to the equilibrium exponentially. (4) Two solutions with the same time-dependent
  drive approach each other exponentially: for `φ(s) = g s` if `g μ_{2,diag}(W) < 1`, and for all
  activations of condition (2) if `g μ_{norm,diag}(W) < 1`. (5) The Clarke subdifferential of `μ̂_D(W)`, the Cholesky criterion, the
  certified bound given the rounding bounds, and the Ritz values. (6) `F(W) ≤ 𝓗(W) ≤ μ_{2,diag}(W)`,
  if `W_EE ≥ 0` for the set `E` in `F(W)`,
  and for `𝓗(W) > 0` and `g ≥ 1/𝓗(W)` an admissible activation without a globally attracting point
  if all time constants are `1`.
* **Corollary 1.** The certificate with two Cholesky factors, given the rounding bounds.
* **Theorem 2.** For `ρ(|W|) > 0`: `α_max(W)/ρ(|W|) ≤ 1`, with equality for irreducible `|W|` exactly
  if `Σ W Σ = |W|` for a diagonal sign matrix `Σ`, which means that all directed cycles have positive
  sign. The static singularities of the linear system, and the three classes of its first crossing.
* **Theorem 3.** The derivative of a simple leading eigenvalue and of `α_max` in the gains, the
  infimum of the sizes of the real diagonal perturbations that destabilize the network with equal time
  constants, and the determinant for `k`
  changed gains.
* **Theorem 4.** Contraction from a Hurwitz comparison matrix of modules, and two bounds for the
  influence of the centre on a contracting periphery. -/
theorem connectome_gain_stability_theorems :
    -- the real matrix `A` with complex entries. All spectra below are complex, unless `spectrum ℝ` stands there
    let cplx : ∀ {m n : Type}, Matrix m n ℝ → Matrix m n ℂ := fun A => A.map (fun x : ℝ => (x : ℂ))
    -- "Largest" in the next comments is meant for nonempty `ι`, as in every network below.
    -- `α_max(W)`, the largest real part of an eigenvalue
    let specAbs : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → ℝ :=
      fun W => sSup ((fun z : ℂ => z.re) '' spectrum ℂ (cplx W))
    -- `ρ(W)`, the largest modulus of an eigenvalue
    let specRad : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → ℝ :=
      fun W => sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (cplx W))
    -- `|W|`, entry by entry
    let absMat : ∀ {m n : Type}, Matrix m n ℝ → Matrix m n ℝ := fun W => W.map (fun x => |x|)
    -- the Euclidean norm `‖x‖₂`
    let nrm2 : ∀ {m : Type} [Fintype m], (m → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
    -- the spectral norm `‖A‖₂` of a real rectangular matrix
    let opNorm2 : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n ℝ → ℝ :=
      fun A => sSup ((fun x => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1})
    -- `D A D'⁻¹` for `D = diag(d)`, `D' = diag(d')`
    let scaledRect : ∀ {m n : Type}, (m → ℝ) → Matrix m n ℝ → (n → ℝ) → Matrix m n ℝ :=
      fun d A d' i j => d i * A i j / d' j
    -- `D W D⁻¹`
    let scaled : ∀ {ι : Type}, (ι → ℝ) → Matrix ι ι ℝ → Matrix ι ι ℝ := fun d W => scaledRect d W d
    -- `(M + Mᵀ)/2`, so `symPart (scaled d W)` is `H(D)` of Eq. (3)
    let symPart : ∀ {ι : Type}, Matrix ι ι ℝ → Matrix ι ι ℝ := fun M => (1 / 2 : ℝ) • (M + Mᵀ)
    -- the largest value of `xᵀ H x` on unit vectors. For symmetric `H` it is the largest eigenvalue
    let rayleighMax : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → ℝ :=
      fun H => sSup ((fun x => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1})
    -- `μ̂_D(W) = λ_max(H(D))`, Eq. (3)
    let muHat : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → Matrix ι ι ℝ → ℝ := fun d W => rayleighMax (symPart (scaled d W))
    -- `ν̂_D(W) = ‖D W D⁻¹‖₂`, Eq. (3)
    let nuHat : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → Matrix ι ι ℝ → ℝ := fun d W => opNorm2 (scaled d W)
    -- `μ_{2,diag}(W)`, the infimum of `μ̂_D(W)` over positive diagonal `D`, Eq. (4)
    let muDiag : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → ℝ := fun W => sInf ((fun d => muHat d W) '' {d | ∀ i, 0 < d i})
    -- `μ_{norm,diag}(W)`, the infimum of `ν̂_D(W)` over positive diagonal `D`, Eq. (4)
    let muNorm : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → ℝ := fun W => sInf ((fun d => nuHat d W) '' {d | ∀ i, 0 < d i})
    -- the principal submatrix `W_SS`
    let subMat : ∀ {ι : Type}, Matrix ι ι ℝ → ∀ (S : Finset ι), Matrix S S ℝ :=
      fun {ι} W S => W.submatrix (fun i : S => (i : ι)) (fun i : S => (i : ι))
    -- `𝓗(W)`, the largest `α_max(W_SS)` over nonempty sets `S`, Eq. (7)
    let hFloor : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → ℝ :=
      fun {ι} _ _ W => sSup {r | ∃ S : Finset ι, S.Nonempty ∧ r = specAbs (subMat W S)}
    -- `F(W)`, the largest of `α_max(W)`, `ρ(W_EE)` and `α_max(W_II)`, without an empty block, Eq. (7)
    let floorF : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → Finset ι → Finset ι → ℝ :=
      fun W E Inh => sSup ({specAbs W} ∪ {r | E.Nonempty ∧ r = specRad (subMat W E)} ∪ {r | Inh.Nonempty ∧ r = specAbs (subMat W Inh)})
    -- condition (2): all difference quotients of every `φ_i` lie in `[0, g]`
    let slopeBounded : ∀ {ι : Type}, ℝ → (ι → ℝ → ℝ) → Prop :=
      fun g φ => ∀ i a b, a ≠ b → 0 ≤ (φ i a - φ i b) / (a - b) ∧ (φ i a - φ i b) / (a - b) ≤ g
    -- the vector `φ(x)`
    let applyAct : ∀ {ι : Type}, (ι → ℝ → ℝ) → (ι → ℝ) → (ι → ℝ) := fun φ x i => φ i (x i)
    -- `x` solves Eq. (1) on `[0, ∞)`: it is continuous there and has the right derivative
    -- `T⁻¹(-x(t) + W φ(x(t)) + I(t))` at every `t ≥ 0`, with `T = diag(τ)`
    let isSol : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → Matrix ι ι ℝ → (ι → ℝ → ℝ) → (ℝ → ι → ℝ) → (ℝ → ι → ℝ) → Prop :=
      fun τ W φ I x => ContinuousOn x (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt x (fun i => (τ i)⁻¹ * (-x t i + (W *ᵥ applyAct φ (x t)) i + I t i)) (Set.Ici t) t
    -- `x` is an equilibrium for the constant drive `I`
    let isEq : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → (ι → ℝ → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop :=
      fun W φ I x => x = W *ᵥ applyAct φ x + I
    -- every eigenvalue has negative real part
    let isHurwitz : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → Prop :=
      fun A => ∀ z ∈ spectrum ℂ (cplx A), z.re < 0
    -- `‖L‖_F²`
    let frobSq : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → ℝ := fun L => ∑ i, ∑ j, L i j ^ 2
    -- `L` is lower triangular with positive diagonal, a Cholesky factor with positive pivots
    let isPosChol : ∀ {ι : Type} [LinearOrder ι], Matrix ι ι ℝ → Prop := fun L => (∀ i j, i < j → L i j = 0) ∧ ∀ i, 0 < L i i
    -- `|yᵀ M y| ≤ c ‖y‖₂²` for all `y`, which follows from `‖M‖₂ ≤ c`
    let qfBound : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℝ → ℝ → Prop := fun M c => ∀ y, |y ⬝ᵥ (M *ᵥ y)| ≤ c * (y ⬝ᵥ y)
    -- `ξ` is a Clarke subgradient of `f` at `x`: `⟨ξ, v⟩ ≤ f°(x; v)` for every `v`, where `f°(x; v)` is
    -- the upper limit of `(f(y + t v) - f(y))/t` for `y → x`, `t ↓ 0`
    let isClarkeSubgrad : ∀ {ι : Type} [Fintype ι], ((ι → ℝ) → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop :=
      fun {ι} _ f x ξ => ∀ v, ((ξ ⬝ᵥ v : ℝ) : EReal) ≤
        limsup (fun p : (ι → ℝ) × ℝ => (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
    -- `χ_EI(W) = α_max(W)/ρ(|W|)`. It is used only for `ρ(|W|) > 0`
    let chiEI : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℝ → ℝ := fun W => specAbs W / specRad (absMat W)
    -- a directed cycle `c 0 → c 1 → ⋯ → c m → c 0` of distinct neurons. There is an edge from `j` to `i` if `W i j ≠ 0`
    let isDirCycle : ∀ {ι : Type} {m : ℕ}, Matrix ι ι ℝ → (Fin (m + 1) → ι) → Prop :=
      fun W c => Function.Injective c ∧ ∀ k, W (c (k + 1)) (c k) ≠ 0
    -- there is a directed path from the first neuron to the second one
    let reach : ∀ {ι : Type}, Matrix ι ι ℝ → ι → ι → Prop := fun W => Relation.ReflTransGen (fun a b => W b a ≠ 0)
    -- `C` is a strongly connected component
    let isSCC : ∀ {ι : Type}, Matrix ι ι ℝ → Finset ι → Prop :=
      fun W C => C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, reach W i j) ∧ ∀ i ∈ C, ∀ j, reach W i j → reach W j i → j ∈ C
    -- `‖Δ‖_∞ = sup |δ_i|`, the maximum for a nonempty finite family, with values in `[0, ∞]`
    let linf : ∀ {ι : Type}, (ι → ℝ) → ENNReal := fun δ => ⨆ i, (‖δ i‖₊ : ENNReal)
    -- `Δ = diag(δ)` as a complex matrix
    let diagC : ∀ {ι : Type} [DecidableEq ι], (ι → ℝ) → Matrix ι ι ℂ := fun δ => diagonal (fun i => (δ i : ℂ))
    -- `μ_{𝒟_ℝ}(M)`: the inverse of the infimum of `‖Δ‖_∞` over real diagonal `Δ` with `det(I - Δ M) = 0`
    let ssvReal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℂ → ENNReal :=
      fun {ι} _ _ M => (⨅ (δ : ι → ℝ) (_ : (1 - diagC δ * M).det = 0), linf δ)⁻¹
    -- `M(iω) = g W ((1 + iω) I - g W)⁻¹`
    let resM : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℝ → Matrix ι ι ℝ → ℝ → Matrix ι ι ℂ :=
      fun g W ω => (g : ℂ) • cplx W * ((1 + Complex.I * ω) • (1 : Matrix _ _ ℂ) - (g : ℂ) • cplx W)⁻¹
    -- `M(0) = g W (I - g W)⁻¹` as a real matrix
    let resM0 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ :=
      fun g W => g • W * (1 - g • W)⁻¹
    -- `δg_crit`: the infimum of `‖Δ‖_∞` over real diagonal `Δ` for which `-I + g (I + Δ) W` has an
    -- eigenvalue `iω` with real `ω`
    let destabAmp : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℝ → Matrix ι ι ℝ → ENNReal :=
      fun {ι} _ _ g W => ⨅ (δ : ι → ℝ) (_ : ∃ ω : ℝ, Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W)))), linf δ
    -- the spectral norm of a complex matrix
    let opNorm2C : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℂ → ℝ :=
      fun A => sSup ((fun x : _ → ℂ => Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2)) '' {x | ∑ i, ‖x i‖ ^ 2 = 1})
    -- `μ_{norm,diag}(M)` for a complex matrix `M`
    let muNormC : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℂ → ℝ :=
      fun M => sInf ((fun d : _ → ℝ => opNorm2C (fun i j => (d i : ℂ) * M i j / (d j : ℂ))) '' {d | ∀ i, 0 < d i})
    -- the sum of the `k` largest values of a finite nonnegative family
    let topKSum : ∀ {ι : Type}, (ι → ℝ) → ℕ → ℝ := fun s k => sSup ((fun T : Finset _ => ∑ i ∈ T, s i) '' {T | T.card ≤ k})
    -- ===== Theorem 1, the bound for |W| of Section 3, and Corollary 1 =====
    -- W has at least one neuron, W₂ is a second matrix for the ratio in 1(2)
    (((∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (W : Matrix ι ι ℝ) (W₂ : Matrix κ κ ℝ),
        -- 1(1), Eq. (5)
        (specAbs W ≤ muDiag W ∧ muDiag W ≤ muNorm W ∧ muNorm W ≤ specRad (absMat W)) ∧
        -- 1(1): a change of column signs does not change ν̂_D
        (∀ (d s : ι → ℝ), (∀ i, 0 < d i) → (∀ j, s j = 1 ∨ s j = -1) → nuHat d (W * diagonal s) = nuHat d W) ∧
        -- 1(1), the example W = -cI. 1(2): homogeneity, and the ratio for a nonzero denominator
        (∀ c : ℝ, 0 < c → muDiag (-(c • (1 : Matrix ι ι ℝ))) = -c ∧ muNorm (-(c • (1 : Matrix ι ι ℝ))) = c ∧
          muDiag (c • W) = c * muDiag W ∧ specAbs (c • W) = c * specAbs W ∧ (muDiag W₂ ≠ 0 → muDiag (c • W) / muDiag (c • W₂) = muDiag W / muDiag W₂)) ∧
        -- Section 3: |W| gives an upper bound
        ((∀ d : ι → ℝ, (∀ i, 0 < d i) → muHat d W ≤ muHat d (absMat W)) ∧ muDiag W ≤ muDiag (absMat W))) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ), 0 < g →
        -- 1(3), the equivalent condition
        (g * muDiag W < 1 ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * muHat d W < 1) ∧
        (∀ (τ : ι → ℝ), (∀ i, 0 < τ i) →
          (g * muDiag W < 1 →
            -- 1(3): one equilibrium, a solution for every initial state, and an exponential bound for every solution
            (∀ (φ : ι → ℝ → ℝ), slopeBounded g φ → ∀ I : ι → ℝ,
              (∃! xs, isEq W φ I xs) ∧ (∀ x₀ : ι → ℝ, ∃ x, x 0 = x₀ ∧ isSol τ W φ (fun _ => I) x) ∧ ∀ xs, isEq W φ I xs → ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
                ∀ x, isSol τ W φ (fun _ => I) x → ∀ t, 0 ≤ t → nrm2 (x t - xs) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - xs)) ∧
            -- 1(4)(a): two solutions of the linear dynamics φ(s) = g s with the same drive I(t)
            (∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ I x y, isSol τ W (fun _ s => g * s) I x → isSol τ W (fun _ s => g * s) I y →
              ∀ t, 0 ≤ t → nrm2 (x t - y t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - y 0))) ∧
          -- 1(4)(b): two solutions of the nonlinear dynamics with the same drive I(t)
          (g * muNorm W < 1 → ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * nuHat d W < 1) ∧
          (∀ d : ι → ℝ, (∀ i, 0 < d i) → g * nuHat d W < 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ φ, slopeBounded g φ →
            ∀ I x y, isSol τ W φ I x → isSol τ W φ I y → ∀ t, 0 ≤ t →
              nrm2 (fun i => d i * Real.sqrt (τ i) * (x t i - y t i)) ≤ Real.exp (-κ * t) * nrm2 (fun i => d i * Real.sqrt (τ i) * (x 0 i - y 0 i))))) ∧
      (∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ),
        -- 1(5): the Clarke subgradient at a unit top eigenvector v
        (∀ x v : ι → ℝ, v ⬝ᵥ v = 1 → symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v = muHat (fun i => Real.exp (x i)) W • v →
          isClarkeSubgrad (fun y => muHat (fun i => Real.exp (y i)) W) x
            (fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k - ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k))) ∧
        -- 1(5): the full Clarke subdifferential
        (∀ x : ι → ℝ, {ξ | isClarkeSubgrad (fun y => muHat (fun i => Real.exp (y i)) W) x ξ} =
          convexHull ℝ {ξ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
            symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v = muHat (fun i => Real.exp (x i)) W • v ∧
            ξ = fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k - ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)}) ∧
        -- 1(5): the exact Cholesky criterion
        (∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ μ : ℝ, muDiag W ≤ muHat d W ∧
          (muHat d W < μ ↔ ∃ L : Matrix ι ι ℝ, isPosChol L ∧ μ • (1 : Matrix ι ι ℝ) - symPart (scaled d W) = L * Lᵀ)) ∧
        -- 1(5), Eq. (6): the certified bound, if the computed factor L obeys Higham's bound and the matrix A₀ was
        -- formed with an error of at most εH. These two rounding bounds are hypotheses
        (∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ (μ₀ γ εH U : ℝ) (L A₀ ΔA : Matrix ι ι ℝ), isPosChol L →
          L * Lᵀ = A₀ + ΔA → qfBound ΔA (γ * frobSq L) →
          qfBound (A₀ - (μ₀ • (1 : Matrix ι ι ℝ) - symPart (scaled d W))) εH → μ₀ + γ * frobSq L + εH ≤ U →
          muDiag W ≤ muHat d W ∧ muHat d W < U) ∧
        -- 1(5): a Ritz value lh with its residual
        (∀ (H : Matrix ι ι ℝ), Hᵀ = H → ∀ (v : ι → ℝ), v ⬝ᵥ v = 1 → ∀ lh : ℝ,
          (∃ μ ∈ spectrum ℝ H, |μ - lh| ≤ nrm2 (H *ᵥ v - lh • v)) ∧ (lh = v ⬝ᵥ (H *ᵥ v) → lh ≤ rayleighMax H))) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ),
        -- 1(6), Eq. (8), for a set E with nonnegative block and any set Inh
        (∀ (E Inh : Finset ι), (∀ i ∈ E, ∀ j ∈ E, 0 ≤ W i j) → ∀ U : ℝ, muDiag W ≤ U →
          floorF W E Inh ≤ hFloor W ∧ hFloor W ≤ muDiag W ∧ muDiag W ≤ U) ∧
        -- 1(6), the linear witness on a maximizing set S, with T = I: an eigenvalue with real part -1 + g 𝓗(W)
        (∀ (g : ℝ), 0 < g → ∀ (S : Finset ι), S.Nonempty → specAbs (subMat W S) = hFloor W →
          slopeBounded g (fun i s => if i ∈ S then g * s else 0) ∧
            ∃ z ∈ spectrum ℂ (cplx (-1 + W * diagonal (fun i => if i ∈ S then g else 0))), z.re = -1 + g * hFloor W) ∧
        -- 1(6), the obstruction, only for 𝓗(W) > 0: for g ≥ 1/𝓗(W) some admissible φ has no point that attracts
        -- every solution
        (∀ (g : ℝ), 0 < hFloor W → 1 / hFloor W ≤ g →
          ∃ φ : ι → ℝ → ℝ, slopeBounded g φ ∧ ¬ ∃ xs, ∀ x, isSol (fun _ => 1) W φ (fun _ => 0) x → Tendsto x atTop (𝓝 xs))) ∧
      -- Corollary 1, Eq. (11): two Cholesky factors, again with the rounding bounds as hypotheses
      (∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ), (∀ i, 0 < d i) →
        ∀ (PD : Matrix ι ι ℝ), PDᵀ = PD → ∀ (lam0 μ₀ γ₁ γ₂ eP εM lamc UL : ℝ) (LP BP ΔP R M₀ ΔM : Matrix ι ι ℝ),
        isPosChol LP → LP * LPᵀ = BP + ΔP → qfBound ΔP (γ₁ * frobSq LP) →
        qfBound (BP - (PD - lam0 • (1 : Matrix ι ι ℝ))) eP → lamc ≤ lam0 - γ₁ * frobSq LP - eP → 0 < lamc →
        isPosChol R → R * Rᵀ = M₀ + ΔM → qfBound ΔM (γ₂ * frobSq R) →
        qfBound (M₀ - (μ₀ • PD - (1 / 2 : ℝ) • (PD * scaled d W + (scaled d W)ᵀ * PD))) εM →
        μ₀ + (γ₂ * frobSq R + εM) / lamc ≤ UL →
        (diagonal d * PD * diagonal d).PosDef ∧
        (∀ y : ι → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((UL • PD - (1 / 2 : ℝ) • (PD * scaled d W + (scaled d W)ᵀ * PD)) *ᵥ y)) ∧
        specAbs W < UL ∧ ∀ g τ : ℝ, 0 < g → 0 < τ → (0 < UL → g ≤ 1 / UL) →
          (∀ z : ι → ℝ, z ≠ 0 → z ⬝ᵥ ((diagonal d * PD * diagonal d * (-1 + g • W)) *ᵥ z) < 0) ∧
          (∀ z₀ : ι → ℝ, ∃ x, x 0 = z₀ ∧ isSol (fun _ => τ) W (fun _ s => g * s) (fun _ => 0) x) ∧
          ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x, isSol (fun _ => τ) W (fun _ s => g * s) (fun _ => 0) x →
            ∀ t, 0 ≤ t → nrm2 (x t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0))) ∧
    -- ===== Theorem 2 =====
     ((∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ),
        -- 2(1)
        (0 < specRad (absMat W) → chiEI W ≤ 1 ∧ ∀ c : ℝ, 0 < c → chiEI (c • W) = chiEI W) ∧
        -- 2(2), |W| irreducible: equality χ_EI = 1 (Wielandt's equality case for |W|, with real signs), and signs of cycles
        ((absMat W).IsIrreducible →
          ((0 < specRad (absMat W) → (chiEI W = 1 ↔ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j|)) ∧
           ((∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j|) ↔
              ∀ (m : ℕ) (c : Fin (m + 1) → ι), isDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k)))) ∧
        -- 2(2), reducible W: a negative cycle in every strongly connected component C with ρ(|W_CC|) = ρ(|W|)
        (0 < specRad (absMat W) → chiEI W < 1 → ∀ C : Finset ι, isSCC W C →
          specRad (absMat (subMat W C)) = specRad (absMat W) →
          ∃ (m : ℕ) (c : Fin (m + 1) → ι), isDirCycle W c ∧ (∀ k, c k ∈ C) ∧ ∏ k, W (c (k + 1)) (c k) < 0)) ∧
      -- 2(2) for Dale matrices W = A diag(s): even numbers of inhibitory neurons
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ), (∀ i j, 0 ≤ A i j) →
        ∀ (s : ι → ℝ), (∀ j, s j = 1 ∨ s j = -1) →
        (∀ (m : ℕ) (c : Fin (m + 1) → ι), isDirCycle (A * diagonal s) c →
          (0 < ∏ k, (A * diagonal s) (c (k + 1)) (c k) ↔ Even (Finset.univ.filter (fun k => s (c k) = -1)).card)) ∧
        ((absMat (A * diagonal s)).IsIrreducible → 0 < specRad (absMat (A * diagonal s)) →
          (chiEI (A * diagonal s) = 1 ↔ ∀ (m : ℕ) (c : Fin (m + 1) → ι), isDirCycle (A * diagonal s) c →
            Even (Finset.univ.filter (fun k => s (c k) = -1)).card))) ∧
      -- 2(3)(a): the static singularities do not depend on the time constants
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ), 0 < g →
        ∀ (τ : ι → ℝ), (∀ i, 0 < τ i) →
        (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W)).det = (∏ i, (τ i)⁻¹) * (-1 + g • W).det ∧
        ((-1 + g • W).det = 0 ↔ g⁻¹ ∈ spectrum ℝ W)) ∧
      -- 2(3)(a): different time constants can give an earlier crossing with ω ≠ 0
      (∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → ℝ) (g ω : ℝ), (∀ i, 0 < τ i) ∧ 0 < specAbs W ∧ 0 < g ∧ g < 1 / specAbs W ∧
        ω ≠ 0 ∧ Complex.I * ω ∈ spectrum ℂ (cplx (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W)))) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) (τ : ℝ), 0 < τ →
        -- 2(3)(b), equal time constants, Class I
        (specAbs W ≤ 0 → ∀ g : ℝ, 0 < g → isHurwitz (τ⁻¹ • (-1 + g • W))) ∧
        -- Class II: a simple real leading eigenvalue with a strict gap
        (0 < specAbs W → (specAbs W : ℂ) ∈ spectrum ℂ (cplx W) →
          rootMultiplicity (specAbs W : ℂ) (cplx W).charpoly = 1 →
          (∀ z ∈ spectrum ℂ (cplx W), z ≠ (specAbs W : ℂ) → z.re < specAbs W) →
          (∀ g : ℝ, 0 < g → g < (specAbs W)⁻¹ → isHurwitz (τ⁻¹ • (-1 + g • W))) ∧
          (0 : ℂ) ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
          rootMultiplicity (0 : ℂ) (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
          ∀ z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))), z ≠ 0 → z.re < 0) ∧
        -- Class III: a simple leading pair α_max ± iω with a strict gap
        (∀ ω : ℝ, 0 < ω → 0 < specAbs W → ((specAbs W : ℂ) + ω * Complex.I) ∈ spectrum ℂ (cplx W) →
          rootMultiplicity ((specAbs W : ℂ) + ω * Complex.I) (cplx W).charpoly = 1 →
          (∀ z ∈ spectrum ℂ (cplx W), z ≠ (specAbs W : ℂ) + ω * Complex.I → z ≠ (specAbs W : ℂ) - ω * Complex.I → z.re < specAbs W) →
          (∀ g : ℝ, 0 < g → g < (specAbs W)⁻¹ → isHurwitz (τ⁻¹ • (-1 + g • W))) ∧
          ((ω / (τ * specAbs W) : ℝ) * Complex.I) ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
          (-(ω / (τ * specAbs W) : ℝ) * Complex.I) ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))) ∧
          rootMultiplicity ((ω / (τ * specAbs W) : ℝ) * Complex.I) (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
          rootMultiplicity (-(ω / (τ * specAbs W) : ℝ) * Complex.I) (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))).charpoly = 1 ∧
          ∀ z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + (specAbs W)⁻¹ • W))),
            z ≠ (ω / (τ * specAbs W) : ℝ) * Complex.I → z ≠ -(ω / (τ * specAbs W) : ℝ) * Complex.I → z.re < 0)))) ∧
    -- ===== Theorem 3 =====
    (((∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ),
        -- 3(1): right and left eigenvector v, u of lam1
        cplx W *ᵥ v = lam1 • v → (cplx W)ᵀ *ᵥ u = lam1 • u → u ⬝ᵥ v ≠ 0 →
        -- 3(1), Eq. (12): the derivative along a given differentiable branch of eigenpairs, for changes of the rows
        (∀ (i : ι) (lam : ℝ → ℂ) (vec : ℝ → ι → ℂ) (lam' : ℂ) (vec' : ι → ℂ),
          HasDerivAt lam lam' 0 → HasDerivAt vec vec' 0 → lam 0 = lam1 → vec 0 = v →
          (∀ᶠ ε in 𝓝 (0 : ℝ), cplx (diagonal ((1 : ι → ℝ) + ε • Pi.single i 1) * W) *ᵥ vec ε = lam ε • vec ε) →
          lam' = lam1 * u i * v i / (u ⬝ᵥ v)) ∧
        -- the same for changes of the columns
        (∀ (i : ι) (lam : ℝ → ℂ) (vec : ℝ → ι → ℂ) (lam' : ℂ) (vec' : ι → ℂ),
          HasDerivAt lam lam' 0 → HasDerivAt vec vec' 0 → lam 0 = lam1 → vec 0 = v →
          (∀ᶠ ε in 𝓝 (0 : ℝ), cplx (W * diagonal ((1 : ι → ℝ) + ε • Pi.single i 1)) *ᵥ vec ε = lam ε • vec ε) →
          lam' = lam1 * u i * v i / (u ⬝ᵥ v)) ∧
        -- the conservation identity
        ∑ i, lam1 * u i * v i / (u ⬝ᵥ v) = lam1 ∧ (lam1.re = specAbs W → ∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re = specAbs W) ∧
        -- 3(1): α_max itself is differentiable at a simple leading eigenvalue with a strict gap, in every gain and jointly
        (v ≠ 0 → lam1.re = specAbs W → rootMultiplicity lam1 (cplx W).charpoly = 1 →
          (∀ z ∈ spectrum ℂ (cplx W), z ≠ lam1 → z ≠ (starRingEnd ℂ) lam1 → z.re < lam1.re) →
          (∀ i : ι,
            HasDerivAt (fun ε : ℝ => specAbs (diagonal ((1 : ι → ℝ) + ε • Pi.single i 1) * W)) (lam1 * u i * v i / (u ⬝ᵥ v)).re 0 ∧
            HasDerivAt (fun ε : ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + ε • Pi.single i 1))) (lam1 * u i * v i / (u ⬝ᵥ v)).re 0) ∧
          HasFDerivAt (fun δ : ι → ℝ => specAbs (diagonal ((1 : ι → ℝ) + δ) * W))
            (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) 0 ∧
          HasFDerivAt (fun δ : ι → ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + δ)))
            (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) 0)) ∧
      -- 3(2): the bound for the linear term of k changed gains
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (a δ : ι → ℝ) (δmax : ℝ), 0 ≤ δmax →
        ∀ (k : ℕ) (S : Finset ι), S.card ≤ k → (∀ i ∈ S, |δ i| ≤ δmax) → |∑ i ∈ S, δ i * a i| ≤ δmax * topKSum (fun i => |a i|) k) ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ), 0 < g → isHurwitz (-1 + g • W) →
        -- 3(3)(a): eigenvalues on the imaginary axis as zeros of determinants
        (∀ (δ : ι → ℝ) (ω : ℝ),
          (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W))) ↔ (1 - diagC δ * resM g W ω).det = 0) ∧
          (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • (W * (1 + diagonal δ)))) ↔ (1 - resM g W ω * diagC δ).det = 0) ∧
          (1 - diagC δ * resM g W ω).det = (1 - resM g W ω * diagC δ).det) ∧
        -- 3(3)(a): δg_crit = 1/sup_ω μ_{𝒟_ℝ}(M(iω)), the bound of μ_{𝒟_ℝ}, and δg_crit as the infimum of ‖Δ‖_∞ over all Δ
        -- for which the matrix is no longer Hurwitz
        destabAmp g W = (⨆ ω : ℝ, ssvReal (resM g W ω))⁻¹ ∧
        (∀ ω : ℝ, ssvReal (resM g W ω) ≤ ENNReal.ofReal (muNormC (resM g W ω))) ∧
        destabAmp g W = ⨅ (δ : ι → ℝ) (_ : ¬ isHurwitz (-1 + g • ((1 + diagonal δ) * W))), linf δ ∧
        -- 3(3)(b), Eq. (13): the k × k determinant
        (∀ (S : Finset ι) (δ : ι → ℝ), (∀ i, i ∉ S → δ i = 0) →
          ((-1 + g • ((1 + diagonal δ) * W)).det = 0 ↔ (1 - diagonal (fun i : S => δ i) * subMat (resM0 g W) S).det = 0)) ∧
        -- one neuron: δ M_ii(0) = 1, so there is a root exactly if M_ii(0) ≠ 0
        (∀ (i : ι) (δ : ℝ), (-1 + g • ((1 + diagonal (Pi.single i δ)) * W)).det = 0 ↔ δ * resM0 g W i i = 1) ∧
        -- a uniform boost δ > 0 on S
        (∀ (S : Finset ι) (δ : ℝ), 0 < δ → ((-1 + g • ((1 + diagonal (fun i => if i ∈ S then δ else 0)) * W)).det = 0 ↔
          δ⁻¹ ∈ spectrum ℝ (subMat (resM0 g W) S))) ∧
        -- the least positive root, if M_SS(0) has a positive real eigenvalue
        (∀ S : Finset ι, (∃ μ ∈ spectrum ℝ (subMat (resM0 g W) S), 0 < μ) →
          IsLeast {δ : ℝ | 0 < δ ∧ (-1 + g • ((1 + diagonal (fun i => if i ∈ S then δ else 0)) * W)).det = 0}
            (sSup {μ : ℝ | μ ∈ spectrum ℝ (subMat (resM0 g W) S) ∧ 0 < μ})⁻¹))) ∧
    -- ===== Theorem 4 =====
    -- 4(1): blk assigns to every neuron its module, no module is empty. C is the comparison matrix
     ((∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (W : Matrix ι ι ℝ) (blk : ι → κ) (g : ℝ),
        Function.Surjective blk → 0 < g → ∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ (C : Matrix κ κ ℝ),
        (∀ a, muHat (fun i : {i // blk i = a} => d i) (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun i : {i // blk i = a} => (i : ι))) < g⁻¹) →
        (∀ a, C a a = -(g⁻¹ - muHat (fun i : {i // blk i = a} => d i) (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun i : {i // blk i = a} => (i : ι))))) →
        (∀ a b, a ≠ b → C a b = opNorm2 (scaledRect (fun i : {i // blk i = a} => d i)
          (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun j : {j // blk j = b} => (j : ι))) (fun j : {j // blk j = b} => d j))) →
        isHurwitz C → ∃ ω : κ → ℝ, (∀ a, 0 < ω a) ∧ muHat (fun i => Real.sqrt (ω (blk i)) * d i) W < g⁻¹ ∧ muDiag W < g⁻¹) ∧
      -- 4(2)(a), Eq. (14): two given equilibria x, y of the periphery with the same drive IP and central rates uC, vC
      (∀ (P Cn : Type) [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Cn] (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ),
        0 < g → ∀ (φ : P → ℝ → ℝ), slopeBounded g φ → ∀ (d : P → ℝ), (∀ i, 0 < d i) → g * muHat d WPP < 1 →
        ∀ (IP x y : P → ℝ) (uC vC : Cn → ℝ), x = WPP *ᵥ applyAct φ x + WPC *ᵥ uC + IP → y = WPP *ᵥ applyAct φ y + WPC *ᵥ vC + IP →
        nrm2 (fun i => d i * (applyAct φ x i - applyAct φ y i)) ≤ g / (1 - g * muHat d WPP) * nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i) ∧
        nrm2 (fun i => d i * (x i - y i)) ≤ (1 + g * nuHat d WPP / (1 - g * muHat d WPP)) * nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i)) ∧
      -- 4(2)(b), Eq. (15): two given solutions x, y of the periphery with the same drive IP(t). The upper limits may be infinite
      (∀ (P Cn : Type) [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Cn] (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ),
        0 < g → ∀ (φ : P → ℝ → ℝ), slopeBounded g φ → ∀ (d : P → ℝ), (∀ i, 0 < d i) → g * nuHat d WPP < 1 →
        ∀ (τ : P → ℝ), (∀ i, 0 < τ i) → ∀ (IP : ℝ → P → ℝ) (uC vC : ℝ → Cn → ℝ) (x y : ℝ → P → ℝ),
        isSol τ WPP φ (fun t => WPC *ᵥ uC t + IP t) x → isSol τ WPP φ (fun t => WPC *ᵥ vC t + IP t) y →
        limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (x t i - y t i)))) atTop ≤
          ENNReal.ofReal (Real.sqrt ((⨆ i, τ i) / (⨅ i, τ i)) / (1 - g * nuHat d WPP)) *
            limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (WPC *ᵥ (uC t - vC t)) i))) atTop))) := by
  intro cplx specAbs specRad absMat nrm2 opNorm2 scaledRect scaled symPart rayleighMax muHat nuHat
    muDiag muNorm subMat hFloor floorF slopeBounded applyAct isSol isEq isHurwitz frobSq isPosChol
    qfBound isClarkeSubgrad chiEI isDirCycle reach isSCC linf diagC ssvReal resM resM0 destabAmp
    opNorm2C muNormC topKSum
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩
  · intro ι κ _ _ _ _ _ W W₂
    refine ⟨ConnectomeGain.thm1_1_sandwich W,
      fun d s _ hs => ConnectomeGain.thm1_1_dale_invariance W d s hs,
      fun c hc => ?_,
      ConnectomeGain.sec3_unsigned_upper_bound W⟩
    have h1 := ConnectomeGain.thm1_1_example (ι := ι) c hc
    have h2 := ConnectomeGain.thm1_2_scale W W₂ c hc
    exact ⟨h1.1, h1.2, h2.1, h2.2.1, fun _ => h2.2.2⟩
  · intro ι _ _ _ W g hg
    refine ⟨ConnectomeGain.thm1_3_equiv W g hg, fun τ hτ => ?_⟩
    have h4b := ConnectomeGain.thm1_4b_nonlinear_incremental W g hg τ hτ
    exact ⟨fun hμ => ⟨fun φ hφ I => ⟨(ConnectomeGain.thm1_3_ges W g hg hμ τ hτ φ hφ I).1,
        fun x₀ => ConnectomeGain.exists_solution W hg τ hφ I x₀,
        (ConnectomeGain.thm1_3_ges W g hg hμ τ hτ φ hφ I).2⟩,
      ConnectomeGain.thm1_4a_linear_incremental W g hg hμ τ hτ⟩, h4b.1, h4b.2⟩
  · intro ι _ _ _ W
    exact ⟨fun x v hv htop => ConnectomeGain.thm1_5_clarke_subgradient W x v hv htop,
      fun x => ConnectomeGain.thm1_5_clarke_full W x,
      fun d hd μ => ConnectomeGain.thm1_5_cholesky_exact W d hd μ,
      fun d hd μ₀ γ εH U L A₀ ΔA hL hfact hΔ hform hU =>
        ConnectomeGain.thm1_5_float_certificate W d hd μ₀ γ εH U L A₀ ΔA hL hfact hΔ hform hU,
      fun H hH v hv lh => ConnectomeGain.thm1_5_ritz H hH v hv lh⟩
  · intro ι _ _ _ W
    exact ⟨fun E Inh hE U hU => ConnectomeGain.thm1_6_floor W E Inh hE U hU,
      fun g hg S hS hmax => ConnectomeGain.thm1_6_witness W g hg S hS hmax,
      fun g hH hg => ConnectomeGain.thm1_6_no_gas W g hH hg⟩
  · intro ι _ _ _ W d hd PD hPD lam0 μ₀ γ₁ γ₂ eP εM lamc UL LP BP ΔP R M₀ ΔM hLP hfP hΔP hBP hlamc hlamc0 hR hfR hΔM hM hUL
    have h := ConnectomeGain.cor1_pencil_certificate W d hd PD hPD lam0 μ₀ γ₁ γ₂ eP εM lamc UL LP BP ΔP R M₀ ΔM hLP hfP hΔP hBP hlamc hlamc0 hR hfR hΔM hM hUL
    refine ⟨h.1, h.2.1, h.2.2.1, fun g τ hg hτ hgU => ⟨(h.2.2.2 g τ hg hτ hgU).1, fun z₀ => ?_, (h.2.2.2 g τ hg hτ hgU).2⟩⟩
    have hlin : ConnectomeGain.SlopeBounded g (fun (_ : ι) s => g * s) := fun _ a b hab => by
      have hq : (g * a - g * b) / (a - b) = g := by
        rw [← mul_sub, mul_div_assoc, div_self (sub_ne_zero.2 hab), mul_one]
      exact ⟨by rw [hq]; exact hg.le, hq.le⟩
    exact ConnectomeGain.exists_solution W hg (fun _ => τ) hlin 0 z₀
  · intro ι _ _ _ W
    exact ⟨fun hρ => ConnectomeGain.thm2_1_chi W hρ,
      fun hirr => ⟨fun hρ => ConnectomeGain.thm2_2_wielandt W hirr hρ, ConnectomeGain.thm2_2_cycles W hirr⟩,
      fun hρ hχ C hC hdom => ConnectomeGain.thm2_2_reducible W hρ hχ C hC hdom⟩
  · intro ι _ _ _ A hA s hs
    exact ⟨fun m c hc => ConnectomeGain.thm2_2_dale_cycle A hA s hs m c hc,
      fun hirr hρ => ConnectomeGain.thm2_2_dale_chi A hA s hs hirr hρ⟩
  · intro ι _ _ _ W g hg τ hτ
    exact ConnectomeGain.thm2_3a_static W g hg τ hτ
  · exact ConnectomeGain.thm2_3a_heterogeneous_example
  · intro ι _ _ _ W τ hτ
    exact ConnectomeGain.thm2_3b_classes W τ hτ
  · intro ι _ _ _ W lam1 v u hv hu huv
    have h1 := ConnectomeGain.thm3_1_sensitivity W lam1 v u hv hu huv
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, fun hv0 hlead hsimple hgap => ?_⟩
    have hF := ConnectomeGain.thm3_1_alpha_frechet W lam1 v u hv hv0 hu huv hlead hsimple hgap
    exact ⟨fun i => ConnectomeGain.thm3_1_alpha_differentiable W lam1 v u hv hv0 hu huv hlead hsimple hgap i, hF.1, hF.2⟩
  · intro ι _ _ _ a δ δmax hδmax k S hS hδ
    exact ConnectomeGain.thm3_2_sparse a δ δmax hδmax k S hS hδ
  · intro ι _ _ _ W g hg hH
    have h3a := ConnectomeGain.thm3_3a_radius W g hg hH
    have h3d := ConnectomeGain.thm3_3a_destabilization W g hg hH
    have h3b := ConnectomeGain.thm3_3b_rank_k W g hg hH
    exact ⟨h3a.1, h3a.2.1, h3a.2.2, h3d, h3b.1, h3b.2.1, h3b.2.2.1, h3b.2.2.2⟩
  · intro ι κ _ _ _ _ _ W blk g _ hg d hd C hmarg hCdiag hCoff hHur
    exact ConnectomeGain.thm4_1_modular W blk g hg d hd C hmarg hCdiag hCoff hHur
  · intro P Cn _ _ _ _ WPP WPC g hg φ hφ d hd hcontr IP x y uC vC hx hy
    exact ConnectomeGain.thm4_2a_steady WPP WPC g hg φ hφ d hd hcontr IP x y uC vC hx hy
  · intro P Cn _ _ _ _ WPP WPC g hg φ hφ d hd hν τ hτ IP uC vC x y hx hy
    exact ConnectomeGain.thm4_2b_dynamic WPP WPC g hg φ hφ d hd hν τ hτ IP uC vC x y hx hy

end ConnectomeGainTarget
