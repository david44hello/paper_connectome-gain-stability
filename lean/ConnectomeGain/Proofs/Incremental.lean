-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import ConnectomeGain.Proofs.SpectralTools
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Incremental contraction, steady-state leakage and the pencil certificate

Euclidean-norm toolkit (Cauchy–Schwarz, Rayleigh-quotient and spectral-norm bounds read off the
`sSup` definitions), a right-derivative Grönwall decay lemma, and the proofs of the incremental
contraction claims, the steady-state leakage bound and the Lyapunov pencil certificate.
-/

@[expose] public section

open Matrix Set Filter Topology

namespace ConnectomeGain

namespace Incremental

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Euclidean norm toolkit -/

theorem dot_self_nonneg (x : m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_self_pos {x : m → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_self_nonneg x) fun h => hx (dotProduct_self_eq_zero.1 h.symm)

theorem nrm2_sq (x : m → ℝ) : nrm2 x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dot_self_nonneg x)

theorem nrm2_nonneg (x : m → ℝ) : 0 ≤ nrm2 x := Real.sqrt_nonneg _

theorem nrm2_pos {x : m → ℝ} (hx : x ≠ 0) : 0 < nrm2 x := Real.sqrt_pos.2 (dot_self_pos hx)

theorem dot_sq_le (x y : m → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [dotProduct]
  simpa only [sq] using h

theorem abs_dot_le (x y : m → ℝ) : |x ⬝ᵥ y| ≤ nrm2 x * nrm2 y := by
  rw [nrm2, nrm2, ← Real.sqrt_mul (dot_self_nonneg x)]
  exact Real.abs_le_sqrt (dot_sq_le x y)

theorem dot_le (x y : m → ℝ) : x ⬝ᵥ y ≤ nrm2 x * nrm2 y :=
  le_trans (le_abs_self _) (abs_dot_le x y)

theorem nrm2_smul (c : ℝ) (v : m → ℝ) : nrm2 (c • v) = |c| * nrm2 v := by
  rw [nrm2, nrm2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem unit_of_ne {x : m → ℝ} (hx : x ≠ 0) :
    ((nrm2 x)⁻¹ • x) ⬝ᵥ ((nrm2 x)⁻¹ • x) = 1 := by
  have hr := (nrm2_pos hx).ne'
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← nrm2_sq x]
  field_simp

/-- Entrywise Cauchy–Schwarz: `‖A x‖² ≤ ‖A‖_F² ‖x‖²`. -/
theorem mulVec_sq_le (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  simp only [mulVec, dotProduct] at h ⊢
  simpa only [sq] using h

theorem nrm2_mulVec_le (A : Matrix m n ℝ) (x : n → ℝ) :
    nrm2 (A *ᵥ x) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) * nrm2 x := by
  rw [nrm2, nrm2, ← Real.sqrt_mul
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))]
  exact Real.sqrt_le_sqrt (mulVec_sq_le A x)

theorem qf_le_frob (H : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ Real.sqrt (∑ i, ∑ j, H i j ^ 2) * (x ⬝ᵥ x) := by
  calc x ⬝ᵥ (H *ᵥ x) ≤ nrm2 x * nrm2 (H *ᵥ x) := dot_le _ _
    _ ≤ nrm2 x * (Real.sqrt (∑ i, ∑ j, H i j ^ 2) * nrm2 x) :=
        mul_le_mul_of_nonneg_left (nrm2_mulVec_le H x) (nrm2_nonneg x)
    _ = Real.sqrt (∑ i, ∑ j, H i j ^ 2) * (x ⬝ᵥ x) := by rw [← nrm2_sq]; ring

/-- The quadratic form of `M` equals that of its symmetric part. -/
theorem qf_transpose (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem dot_mulVec_symm {P : Matrix m m ℝ} (hP : Pᵀ = P) (x y : m → ℝ) :
    x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

theorem qf_symPart (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (symPart M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  have h := qf_transpose M x
  simp only [symPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

theorem rayleigh_bdd (H : Matrix m m ℝ) :
    BddAbove ((fun x : m → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨Real.sqrt (∑ i, ∑ j, H i j ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := qf_le_frob H x
  rw [show x ⬝ᵥ x = 1 from hx, mul_one] at h
  exact h

/-- `xᵀ H x ≤ λ_max(H) ‖x‖²` for every `x`, read off the `sSup` definition by scaling. -/
theorem qf_le_rayleighMax (H : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hr := (nrm2_pos hx).ne'
  have hle : ((nrm2 x)⁻¹ • x) ⬝ᵥ (H *ᵥ ((nrm2 x)⁻¹ • x)) ≤ rayleighMax H :=
    le_csSup (rayleigh_bdd H) ⟨_, unit_of_ne hx, rfl⟩
  have e : x ⬝ᵥ (H *ᵥ x) =
      nrm2 x ^ 2 * (((nrm2 x)⁻¹ • x) ⬝ᵥ (H *ᵥ ((nrm2 x)⁻¹ • x))) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  rw [e, ← nrm2_sq x, mul_comm (rayleighMax H)]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem opNorm2_bdd (A : Matrix m n ℝ) :
    BddAbove ((fun x : n → ℝ => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := nrm2_mulVec_le A x
  have h1 : nrm2 x = 1 := by rw [nrm2, show x ⬝ᵥ x = 1 from hx, Real.sqrt_one]
  rw [h1, mul_one] at h
  exact h

theorem opNorm2_nonneg (A : Matrix m n ℝ) : 0 ≤ opNorm2 A :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ nrm2_nonneg _

/-- `‖A x‖₂ ≤ ‖A‖₂ ‖x‖₂` for every `x`, read off the `sSup` definition by scaling. -/
theorem nrm2_le_opNorm2 (A : Matrix m n ℝ) (x : n → ℝ) :
    nrm2 (A *ᵥ x) ≤ opNorm2 A * nrm2 x := by
  by_cases hx : x = 0
  · simp [hx, nrm2]
  have hr := nrm2_pos hx
  have hle : nrm2 (A *ᵥ ((nrm2 x)⁻¹ • x)) ≤ opNorm2 A :=
    le_csSup (opNorm2_bdd A) ⟨_, unit_of_ne hx, rfl⟩
  rw [mulVec_smul, nrm2_smul, abs_of_pos (inv_pos.2 hr)] at hle
  have := mul_le_mul_of_nonneg_left hle hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm] at this

/-! ### Diagonal scalings -/

theorem scaled_mulVec (d : m → ℝ) (hd : ∀ i, 0 < d i) (W : Matrix m m ℝ) (u : m → ℝ) :
    scaled d W *ᵥ (fun j => d j * u j) = fun i => d i * (W *ᵥ u) i := by
  ext i
  simp only [scaled, scaledRect, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (hd j).ne'
  field_simp

/-! ### Right-derivative Grönwall decay -/

/-- If `V` is continuous on `[0, ∞)` with right derivatives `V' t ≤ -k V t` at every `t ≥ 0`,
then `V t ≤ V 0 e^{-k t}`. -/
theorem decay_of_right_deriv {V V' : ℝ → ℝ} {k : ℝ} (hc : ContinuousOn V (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hb : ∀ t, 0 ≤ t → V' t ≤ -k * V t) (t : ℝ) (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-k * t) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := V) (f' := V') (δ := V 0)
    (K := -k) (ε := 0) (a := 0) (b := t) (hc.mono Icc_subset_Ici_self)
    (fun x hx r hr => ((hd x hx.1).liminf_right_slope_le hr).mono fun z hz => by
      rwa [slope_def_module, smul_eq_mul] at hz)
    le_rfl (fun x hx => by rw [add_zero]; exact hb x hx.1) t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at h

/-! ### Right derivatives of quadratic forms along trajectories -/

theorem wsq_hasDeriv {z : ℝ → m → ℝ} {z' : m → ℝ} {s : Set ℝ} {t : ℝ} (w : m → ℝ)
    (h : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun r => ∑ i, w i * z r i ^ 2) (∑ i, w i * (2 * z t i * z' i)) s t := by
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hi := ((hasDerivWithinAt_pi.1 h i).mul (hasDerivWithinAt_pi.1 h i)).const_mul (w i)
  convert hi using 1
  · funext r; simp only [Pi.mul_apply]; ring
  · ring

theorem qf_hasDeriv {z : ℝ → m → ℝ} {z' : m → ℝ} {s : Set ℝ} {t : ℝ} (P : Matrix m m ℝ)
    (h : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun r => z r ⬝ᵥ (P *ᵥ z r)) (z' ⬝ᵥ (P *ᵥ z t) + z t ⬝ᵥ (P *ᵥ z')) s t := by
  have hc : ∀ i, HasDerivWithinAt (fun r => z r i) (z' i) s t := hasDerivWithinAt_pi.1 h
  have hM : ∀ i, HasDerivWithinAt (fun r => (P *ᵥ z r) i) ((P *ᵥ z') i) s t := by
    intro i
    simp only [mulVec, dotProduct]
    exact HasDerivWithinAt.fun_sum fun j _ => (hc j).const_mul (P i j)
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hc i).mul (hM i)
  simp only [dotProduct]
  convert hs using 1
  rw [← Finset.sum_add_distrib]

/-! ### Activation slopes and incremental dynamics -/

omit [Fintype m] in
theorem slope_facts {g : ℝ} {φ : m → ℝ → ℝ} (hφ : SlopeBounded g φ) (i : m) (a b : ℝ) :
    |φ i a - φ i b| ≤ g * |a - b| ∧ (φ i a - φ i b) ^ 2 ≤ g * ((φ i a - φ i b) * (a - b)) := by
  by_cases hab : a = b
  · subst hab; simp
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  obtain ⟨h0, h1⟩ := hφ i a b hab
  have e : φ i a - φ i b = (φ i a - φ i b) / (a - b) * (a - b) := (div_mul_cancel₀ _ hne).symm
  generalize (φ i a - φ i b) / (a - b) = q at e h0 h1
  rw [e, abs_mul, abs_of_nonneg h0]
  refine ⟨mul_le_mul_of_nonneg_right h1 (abs_nonneg _), ?_⟩
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h0) (sq_nonneg (a - b))
  nlinarith [h2]

theorem field_sub (τ : m → ℝ) (W : Matrix m m ℝ) (φ : m → ℝ → ℝ) (I a b : m → ℝ) (i : m) :
    field τ W φ I a i - field τ W φ I b i =
      (τ i)⁻¹ * (-(a i - b i) + (W *ᵥ (applyAct φ a - applyAct φ b)) i) := by
  simp only [field, mulVec_sub, Pi.sub_apply]
  ring

/-- Weighted energy decay for the difference of two solutions with a common drive: if the
coupling term `Σ dᵢ² zᵢ (W u)ᵢ` is at most `β Σ dᵢ² zᵢ²` with `β < 1`, the energy
`Σ dᵢ² τᵢ zᵢ²` decays at rate `2(1 - β)/τ_max`. -/
theorem incr_core (W : Matrix m m ℝ) (τ : m → ℝ) (hτ : ∀ i, 0 < τ i) (d : m → ℝ)
    (φ : m → ℝ → ℝ) (I : ℝ → m → ℝ) (x y : ℝ → m → ℝ)
    (hx : IsSolution τ W φ I x) (hy : IsSolution τ W φ I y) (β τm : ℝ) (hβ : β < 1)
    (hτm : ∀ i, τ i ≤ τm) (hτm0 : 0 < τm)
    (hS : ∀ t, 0 ≤ t → ∑ i, d i ^ 2 * (x t i - y t i) *
        (W *ᵥ (applyAct φ (x t) - applyAct φ (y t))) i ≤
      β * ∑ i, d i ^ 2 * (x t i - y t i) ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i, d i ^ 2 * τ i * (x t i - y t i) ^ 2 ≤
      (∑ i, d i ^ 2 * τ i * (x 0 i - y 0 i) ^ 2) * Real.exp (-(2 * (1 - β) / τm) * t) := by
  have hzc : ContinuousOn (fun r => x r - y r) (Ici 0) := hx.1.sub hy.1
  have hVc : ContinuousOn (fun r => ∑ i, d i ^ 2 * τ i * (x r i - y r i) ^ 2) (Ici 0) := by
    have hcont : Continuous fun v : m → ℝ => ∑ i, d i ^ 2 * τ i * v i ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)
    exact hcont.comp_continuousOn hzc
  have hVd : ∀ r, 0 ≤ r → HasDerivWithinAt
      (fun r => ∑ i, d i ^ 2 * τ i * (x r i - y r i) ^ 2)
      (∑ i, d i ^ 2 * τ i * (2 * (x r i - y r i) *
        (field τ W φ (I r) (x r) i - field τ W φ (I r) (y r) i))) (Ici r) r :=
    fun r hr => wsq_hasDeriv (z := fun r => x r - y r) _ ((hx.2 r hr).sub (hy.2 r hr))
  refine decay_of_right_deriv hVc hVd (fun r hr => ?_) t ht
  have e : ∑ i, d i ^ 2 * τ i * (2 * (x r i - y r i) *
        (field τ W φ (I r) (x r) i - field τ W φ (I r) (y r) i)) =
      2 * (∑ i, d i ^ 2 * (x r i - y r i) * (W *ᵥ (applyAct φ (x r) - applyAct φ (y r))) i -
        ∑ i, d i ^ 2 * (x r i - y r i) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [field_sub]
    have := (hτ i).ne'
    field_simp
    ring
  have hQ : ∑ i, d i ^ 2 * τ i * (x r i - y r i) ^ 2 ≤
      τm * ∑ i, d i ^ 2 * (x r i - y r i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have : d i ^ 2 * τ i * (x r i - y r i) ^ 2 = τ i * (d i ^ 2 * (x r i - y r i) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hτm i) (by positivity)
  have hk : 0 < 2 * (1 - β) / τm := div_pos (by linarith) hτm0
  rw [e]
  have h1 := hS r hr
  calc _ ≤ 2 * (β * ∑ i, d i ^ 2 * (x r i - y r i) ^ 2 -
        ∑ i, d i ^ 2 * (x r i - y r i) ^ 2) := by linarith
    _ = -(2 * (1 - β) / τm) * (τm * ∑ i, d i ^ 2 * (x r i - y r i) ^ 2) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hQ (neg_nonpos.2 hk.le)

/-- `Σ dᵢ² zᵢ (W u)ᵢ = (D z) ⬝ (D W D⁻¹)(D u)`. -/
theorem coupling_eq (d : m → ℝ) (hd : ∀ i, 0 < d i) (W : Matrix m m ℝ) (z u : m → ℝ) :
    ∑ i, d i ^ 2 * z i * (W *ᵥ u) i =
      (fun i => d i * z i) ⬝ᵥ (scaled d W *ᵥ (fun j => d j * u j)) := by
  rw [scaled_mulVec d hd, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dsq_eq (d z : m → ℝ) :
    ∑ i, d i ^ 2 * z i ^ 2 = (fun i => d i * z i) ⬝ᵥ (fun i => d i * z i) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem nrm2_add_le (a b : m → ℝ) : nrm2 (a + b) ≤ nrm2 a + nrm2 b := by
  have h : (a + b) ⬝ᵥ (a + b) ≤ (nrm2 a + nrm2 b) ^ 2 := by
    have := dot_le a b
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a, add_sq, nrm2_sq,
      nrm2_sq]
    linarith
  rw [nrm2]
  calc Real.sqrt _ ≤ Real.sqrt ((nrm2 a + nrm2 b) ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_sq (add_nonneg (nrm2_nonneg a) (nrm2_nonneg b))

theorem sqrt_decay {X Y κ t : ℝ} (hY : 0 ≤ Y) (h : X ≤ Y * Real.exp (-(2 * κ) * t)) :
    Real.sqrt X ≤ Real.exp (-κ * t) * Real.sqrt Y := by
  have e : Real.exp (-(2 * κ) * t) = Real.exp (-κ * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e] at h
  calc Real.sqrt X ≤ Real.sqrt (Y * Real.exp (-κ * t) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt Y * Real.exp (-κ * t) := by
        rw [Real.sqrt_mul hY, Real.sqrt_sq (Real.exp_pos _).le]
    _ = _ := mul_comm _ _

theorem nrm2_act_le {g : ℝ} (hg : 0 < g) {φ : m → ℝ → ℝ} (hφ : SlopeBounded g φ)
    (d a b : m → ℝ) :
    nrm2 (fun j => d j * (applyAct φ a - applyAct φ b) j) ≤
      g * nrm2 (fun i => d i * (a i - b i)) := by
  have h : (fun j => d j * (applyAct φ a - applyAct φ b) j) ⬝ᵥ
      (fun j => d j * (applyAct φ a - applyAct φ b) j) ≤
      g ^ 2 * ((fun i => d i * (a i - b i)) ⬝ᵥ (fun i => d i * (a i - b i))) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (slope_facts hφ i (a i) (b i)).1 (abs_nonneg (d i))
    simp only [applyAct, Pi.sub_apply]
    calc d i * (φ i (a i) - φ i (b i)) * (d i * (φ i (a i) - φ i (b i)))
        = (|d i| * |φ i (a i) - φ i (b i)|) ^ 2 := by rw [← abs_mul, sq_abs]; ring
      _ ≤ (|d i| * (g * |a i - b i|)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = g ^ 2 * (d i * (a i - b i) * (d i * (a i - b i))) := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  rw [nrm2]
  calc Real.sqrt _ ≤ Real.sqrt (g ^ 2 * _) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le, nrm2]

theorem coupling_nu (d : m → ℝ) (hd : ∀ i, 0 < d i) (W : Matrix m m ℝ) {g : ℝ} (hg : 0 < g)
    {φ : m → ℝ → ℝ} (hφ : SlopeBounded g φ) (a b : m → ℝ) :
    ∑ i, d i ^ 2 * (a i - b i) * (W *ᵥ (applyAct φ a - applyAct φ b)) i ≤
      g * nuHat d W * ∑ i, d i ^ 2 * (a i - b i) ^ 2 := by
  have e := coupling_eq d hd W (fun i => a i - b i) (applyAct φ a - applyAct φ b)
  have e2 := dsq_eq d (fun i => a i - b i)
  rw [e, e2, ← nrm2_sq]
  have hn := nrm2_le_opNorm2 (scaled d W) (fun j => d j * (applyAct φ a - applyAct φ b) j)
  have ha := nrm2_act_le hg hφ d a b
  have h0 := opNorm2_nonneg (scaled d W)
  have hz := nrm2_nonneg (fun i => d i * (a i - b i))
  calc _ ≤ nrm2 (fun i => d i * (a i - b i)) *
        nrm2 (scaled d W *ᵥ fun j => d j * (applyAct φ a - applyAct φ b) j) := dot_le _ _
    _ ≤ nrm2 (fun i => d i * (a i - b i)) *
        (opNorm2 (scaled d W) * (g * nrm2 (fun i => d i * (a i - b i)))) :=
        mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left ha h0)) hz
    _ = _ := by rw [nuHat]; ring

theorem coupling_mu (d : m → ℝ) (hd : ∀ i, 0 < d i) (W : Matrix m m ℝ) {g : ℝ} (hg : 0 < g)
    (a b : m → ℝ) :
    ∑ i, d i ^ 2 * (a i - b i) *
        (W *ᵥ (applyAct (fun _ s => g * s) a - applyAct (fun _ s => g * s) b)) i ≤
      g * muHat d W * ∑ i, d i ^ 2 * (a i - b i) ^ 2 := by
  have hu : applyAct (fun (_ : m) s => g * s) a - applyAct (fun (_ : m) s => g * s) b =
      g • (fun i => a i - b i) := by
    funext i; simp [applyAct, mul_sub]
  rw [hu, mulVec_smul]
  have e := coupling_eq d hd W (fun i => a i - b i) (fun i => a i - b i)
  have e2 := dsq_eq d (fun i => a i - b i)
  try simp only at e e2
  have hq := qf_le_rayleighMax (symPart (scaled d W)) (fun i => d i * (a i - b i))
  rw [qf_symPart] at hq
  calc ∑ i, d i ^ 2 * (a i - b i) * (g • (W *ᵥ fun i => a i - b i)) i
      = g * ∑ i, d i ^ 2 * (a i - b i) * (W *ᵥ fun i => a i - b i) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ ≤ g * (muHat d W * ∑ i, d i ^ 2 * (a i - b i) ^ 2) := by
        rw [e, e2]; exact mul_le_mul_of_nonneg_left hq hg.le
    _ = _ := by ring

theorem w_dot (d τ z : m → ℝ) (hτ : ∀ i, 0 < τ i) :
    (fun i => d i * Real.sqrt (τ i) * z i) ⬝ᵥ (fun i => d i * Real.sqrt (τ i) * z i) =
      ∑ i, d i ^ 2 * τ i * z i ^ 2 := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Real.mul_self_sqrt (hτ i).le
  calc _ = d i ^ 2 * (Real.sqrt (τ i) * Real.sqrt (τ i)) * z i ^ 2 := by ring
    _ = _ := by rw [this]

/-! ### Tools for the pencil certificate -/

theorem qfb_nonneg [Nonempty m] {M : Matrix m m ℝ} {c : ℝ} (h : QFBound M c) : 0 ≤ c := by
  have hy : (fun _ : m => (1 : ℝ)) ≠ 0 := fun h0 => by
    have := congrFun h0 (Classical.arbitrary m)
    simp at this
  have hp := dot_self_pos hy
  have h1 := (abs_nonneg _).trans (h fun _ => 1)
  by_contra hc
  push Not at hc
  nlinarith

theorem gram_qf (L : Matrix m m ℝ) (y : m → ℝ) :
    y ⬝ᵥ ((L * Lᵀ) *ᵥ y) = (Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem chol_inj [DecidableEq m] [LinearOrder m] {L : Matrix m m ℝ} (hL : IsPosCholFactor L)
    {y : m → ℝ} (hy : y ≠ 0) : Lᵀ *ᵥ y ≠ 0 := by
  intro h
  apply hy
  refine eq_zero_of_mulVec_eq_zero ?_ h
  rw [det_transpose, det_of_isLowerTriangular L (fun i j hij => hL.1 i j (by simpa using hij))]
  exact (Finset.prod_pos fun i _ => hL.2 i).ne'

theorem diag_mulVec [DecidableEq m] (d v : m → ℝ) : diagonal d *ᵥ v = fun i => d i * v i := by
  funext i
  simp [mulVec_diagonal]

theorem diag_scaled [DecidableEq m] (d : m → ℝ) (hd : ∀ i, 0 < d i) (W : Matrix m m ℝ)
    (z : m → ℝ) : diagonal d *ᵥ (W *ᵥ z) = scaled d W *ᵥ (diagonal d *ᵥ z) := by
  rw [diag_mulVec, diag_mulVec, scaled_mulVec d hd]

theorem qf_conj [DecidableEq m] (d : m → ℝ) (M : Matrix m m ℝ) (z w : m → ℝ) :
    z ⬝ᵥ ((diagonal d * M * diagonal d) *ᵥ w) =
      (diagonal d *ᵥ z) ⬝ᵥ (M *ᵥ (diagonal d *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  congr 1
  funext i
  simp [mulVec_diagonal, vecMul_diagonal, mul_comm]

theorem qf_sym (PD A : Matrix m m ℝ) (hPD : PDᵀ = PD) (y : m → ℝ) :
    y ⬝ᵥ (((1 / 2 : ℝ) • (PD * A + Aᵀ * PD)) *ᵥ y) = y ⬝ᵥ (PD *ᵥ (A *ᵥ y)) := by
  have h : y ⬝ᵥ ((Aᵀ * PD) *ᵥ y) = y ⬝ᵥ (PD *ᵥ (A *ᵥ y)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_mulVec_symm hPD]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, ← mulVec_mulVec, smul_eq_mul]
  ring

theorem qf_smul (A : Matrix m m ℝ) (s : ℝ) (w : m → ℝ) :
    (s • w) ⬝ᵥ (A *ᵥ (s • w)) = s * s * (w ⬝ᵥ (A *ᵥ w)) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Compactness of the unit sphere: a negative definite quadratic form is uniformly dominated by
any positive definite one. -/
theorem unif_neg [Nonempty m] (A B : Matrix m m ℝ)
    (hA : ∀ z : m → ℝ, z ≠ 0 → z ⬝ᵥ (A *ᵥ z) < 0)
    (hB : ∀ z : m → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (B *ᵥ z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : m → ℝ, z ⬝ᵥ (A *ᵥ z) ≤ -c * (z ⬝ᵥ (B *ᵥ z)) := by
  have hS : IsCompact (Metric.sphere (0 : m → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcA : Continuous fun z : m → ℝ => z ⬝ᵥ (A *ᵥ z) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hcB : Continuous fun z : m → ℝ => z ⬝ᵥ (B *ᵥ z) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hne0 : ∀ w ∈ Metric.sphere (0 : m → ℝ) 1, w ≠ 0 := by
    intro w hw h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨u, hu, hmaxA⟩ := hS.exists_isMaxOn hne hcA.continuousOn
  obtain ⟨v, hv, hmaxB⟩ := hS.exists_isMaxOn hne hcB.continuousOn
  have hA0 := hA u (hne0 u hu)
  have hB0 := hB v (hne0 v hv)
  refine ⟨-(u ⬝ᵥ (A *ᵥ u)) / (v ⬝ᵥ (B *ᵥ v)), div_pos (neg_pos.2 hA0) hB0, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : m → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
  have hzw : z = ‖z‖ • (‖z‖⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
  have h1 : (‖z‖⁻¹ • z) ⬝ᵥ (A *ᵥ (‖z‖⁻¹ • z)) ≤ u ⬝ᵥ (A *ᵥ u) := hmaxA hw
  have h2 : (‖z‖⁻¹ • z) ⬝ᵥ (B *ᵥ (‖z‖⁻¹ • z)) ≤ v ⬝ᵥ (B *ᵥ v) := hmaxB hw
  have key : (‖z‖⁻¹ • z) ⬝ᵥ (A *ᵥ (‖z‖⁻¹ • z)) ≤
      -(-(u ⬝ᵥ (A *ᵥ u)) / (v ⬝ᵥ (B *ᵥ v))) * ((‖z‖⁻¹ • z) ⬝ᵥ (B *ᵥ (‖z‖⁻¹ • z))) := by
    have : -(u ⬝ᵥ (A *ᵥ u)) / (v ⬝ᵥ (B *ᵥ v)) * ((‖z‖⁻¹ • z) ⬝ᵥ (B *ᵥ (‖z‖⁻¹ • z))) ≤
        -(u ⬝ᵥ (A *ᵥ u)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB0]
      exact mul_le_mul_of_nonneg_left h2 (neg_pos.2 hA0).le
    linarith
  have eA := qf_smul A ‖z‖ (‖z‖⁻¹ • z)
  have eB := qf_smul B ‖z‖ (‖z‖⁻¹ • z)
  rw [← hzw] at eA eB
  rw [eA, eB]
  have hz2 : 0 ≤ ‖z‖ * ‖z‖ := by positivity
  have := mul_le_mul_of_nonneg_left key hz2
  linarith

/-- Real and imaginary parts of a complex eigenvector of a real matrix. -/
theorem eig_re_im (W : Matrix m m ℝ) {z : ℂ} {v : m → ℂ} (hv : cplx W *ᵥ v = z • v) :
    W *ᵥ (fun i => (v i).re) = z.re • (fun i => (v i).re) - z.im • (fun i => (v i).im) ∧
      W *ᵥ (fun i => (v i).im) = z.im • (fun i => (v i).re) + z.re • (fun i => (v i).im) := by
  constructor <;> funext i
  · have h := congrArg Complex.re (congrFun hv i)
    simp [mulVec, dotProduct, cplx, Complex.re_sum, Complex.mul_re] at h ⊢
    linarith
  · have h := congrArg Complex.im (congrFun hv i)
    simp [mulVec, dotProduct, cplx, Complex.im_sum, Complex.mul_im] at h ⊢
    linarith

end Incremental

open Incremental

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear dynamics: `g μ_{2,diag}(W) < 1` gives global exponential incremental contraction. -/
theorem thm1_4a_linear_incremental_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (hμ : g * muDiag W < 1) (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (I : ℝ → ι → ℝ) (x y : ℝ → ι → ℝ),
      IsSolution τ W (fun _ s => g * s) I x → IsSolution τ W (fun _ s => g * s) I y →
        ∀ t : ℝ, 0 ≤ t → nrm2 (x t - y t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - y 0) := by
  have hlt : muDiag W < 1 / g := by rw [lt_div_iff₀ hg]; linarith
  have hne : ((fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}).Nonempty :=
    ⟨_, ⟨fun _ => 1, fun _ => one_pos, rfl⟩⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne hlt
  have hβ : g * muHat d W < 1 := by rwa [lt_div_iff₀ hg, mul_comm] at h
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max τ
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun i => d i ^ 2 * τ i
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun i => d i ^ 2 * τ i
  have ha : 0 < d j₀ ^ 2 * τ j₀ := mul_pos (pow_pos (hd j₀) 2) (hτ j₀)
  have hb : 0 < d k₀ ^ 2 * τ k₀ := mul_pos (pow_pos (hd k₀) 2) (hτ k₀)
  refine ⟨Real.sqrt ((d k₀ ^ 2 * τ k₀) / (d j₀ ^ 2 * τ j₀)), (1 - g * muHat d W) / τ i₀,
    Real.sqrt_pos.2 (div_pos hb ha), div_pos (by linarith) (hτ i₀),
    fun I x y hx hy t ht => ?_⟩
  have hV := incr_core W τ hτ d _ I x y hx hy (g * muHat d W) (τ i₀) hβ hi₀ (hτ i₀)
    (fun r _ => coupling_mu d hd W hg (x r) (y r)) t ht
  have hrate : 2 * (1 - g * muHat d W) / τ i₀ = 2 * ((1 - g * muHat d W) / τ i₀) := by ring
  rw [hrate] at hV
  have hlow : (d j₀ ^ 2 * τ j₀) * ((x t - y t) ⬝ᵥ (x t - y t)) ≤
      ∑ i, d i ^ 2 * τ i * (x t i - y t i) ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply, ← sq]
    exact mul_le_mul_of_nonneg_right (hj₀ i) (sq_nonneg _)
  have hup : ∑ i, d i ^ 2 * τ i * (x 0 i - y 0 i) ^ 2 ≤
      (d k₀ ^ 2 * τ k₀) * ((x 0 - y 0) ⬝ᵥ (x 0 - y 0)) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply, ← sq]
    exact mul_le_mul_of_nonneg_right (hk₀ i) (sq_nonneg _)
  have hE := (Real.exp_pos (-(2 * ((1 - g * muHat d W) / τ i₀)) * t)).le
  have h3 : (d j₀ ^ 2 * τ j₀) * ((x t - y t) ⬝ᵥ (x t - y t)) ≤
      (d k₀ ^ 2 * τ k₀) * ((x 0 - y 0) ⬝ᵥ (x 0 - y 0)) *
        Real.exp (-(2 * ((1 - g * muHat d W) / τ i₀)) * t) :=
    hlow.trans (hV.trans (mul_le_mul_of_nonneg_right hup hE))
  have hX : (x t - y t) ⬝ᵥ (x t - y t) ≤
      ((d k₀ ^ 2 * τ k₀) / (d j₀ ^ 2 * τ j₀) * ((x 0 - y 0) ⬝ᵥ (x 0 - y 0))) *
        Real.exp (-(2 * ((1 - g * muHat d W) / τ i₀)) * t) := by
    have e : (d k₀ ^ 2 * τ k₀) / (d j₀ ^ 2 * τ j₀) * ((x 0 - y 0) ⬝ᵥ (x 0 - y 0)) *
        Real.exp (-(2 * ((1 - g * muHat d W) / τ i₀)) * t) =
        (d k₀ ^ 2 * τ k₀) * ((x 0 - y 0) ⬝ᵥ (x 0 - y 0)) *
          Real.exp (-(2 * ((1 - g * muHat d W) / τ i₀)) * t) / (d j₀ ^ 2 * τ j₀) := by
      field_simp
    rw [e, le_div_iff₀ ha]
    linarith
  have hfin := sqrt_decay
    (mul_nonneg (div_pos hb ha).le (dot_self_nonneg (x 0 - y 0))) hX
  rw [Real.sqrt_mul (div_pos hb ha).le] at hfin
  rw [nrm2, nrm2]
  linarith

/-- Slope-bounded dynamics: `g μ_{norm,diag}(W) < 1` yields a positive diagonal `D` with
`g ν̂_D(W) < 1`, and any such `D` gives exponential contraction of `‖D T^{1/2} (x - x̃)‖₂`. -/
theorem thm1_4b_nonlinear_incremental_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ)
    (hg : 0 < g) (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
    (g * muNorm W < 1 → ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * nuHat d W < 1) ∧
      ∀ d : ι → ℝ, (∀ i, 0 < d i) → g * nuHat d W < 1 →
        ∃ κ : ℝ, 0 < κ ∧ ∀ (φ : ι → ℝ → ℝ), SlopeBounded g φ →
          ∀ (I : ℝ → ι → ℝ) (x y : ℝ → ι → ℝ), IsSolution τ W φ I x → IsSolution τ W φ I y →
            ∀ t : ℝ, 0 ≤ t →
              nrm2 (fun i => d i * Real.sqrt (τ i) * (x t i - y t i)) ≤
                Real.exp (-κ * t) * nrm2 (fun i => d i * Real.sqrt (τ i) * (x 0 i - y 0 i)) := by
  refine ⟨fun hμ => ?_, fun d hd hν => ?_⟩
  · have hlt : muNorm W < 1 / g := by rw [lt_div_iff₀ hg]; linarith
    have hne : ((fun d => nuHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}).Nonempty :=
      ⟨_, ⟨fun _ => 1, fun _ => one_pos, rfl⟩⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨d, hd, by rwa [lt_div_iff₀ hg, mul_comm] at h⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max τ
    refine ⟨(1 - g * nuHat d W) / τ i₀, div_pos (by linarith) (hτ i₀),
      fun φ hφ I x y hx hy t ht => ?_⟩
    have hV := incr_core W τ hτ d φ I x y hx hy (g * nuHat d W) (τ i₀) hν hi₀ (hτ i₀)
      (fun r _ => coupling_nu d hd W hg hφ (x r) (y r)) t ht
    have hrate : 2 * (1 - g * nuHat d W) / τ i₀ = 2 * ((1 - g * nuHat d W) / τ i₀) := by ring
    rw [hrate] at hV
    rw [nrm2, nrm2, w_dot d τ (fun i => x t i - y t i) hτ,
      w_dot d τ (fun i => x 0 i - y 0 i) hτ]
    exact sqrt_decay (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hτ i).le) (sq_nonneg _)) hV

/-- The Lyapunov pencil certificate: real-arithmetic deductions from the computed Cholesky
factors give `P = D P_D D ≻ 0`, a strict pencil inequality, `α_max(W) < U_L` and global
exponential stability of the linear dynamics for every admissible gain. -/
theorem cor1_pencil_certificate_proof [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ)
    (d : ι → ℝ)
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
            ∀ t : ℝ, 0 ≤ t → nrm2 (x t) ≤ C * Real.exp (-κ * t) * nrm2 (x 0) := by
  set S := (1 / 2 : ℝ) • (PD * scaled d W + (scaled d W)ᵀ * PD) with hS
  set P := diagonal d * PD * diagonal d with hP
  -- the computed factor of `P_D - λ₀ I` certifies `yᵀ P_D y ≥ λ_cert ‖y‖²`
  have hPDlow : ∀ y : ι → ℝ, lamc * (y ⬝ᵥ y) ≤ y ⬝ᵥ (PD *ᵥ y) := by
    intro y
    have h1 := abs_le.1 (hBP y)
    have h2 := abs_le.1 (hΔP y)
    have e1 : y ⬝ᵥ ((BP - (PD - lam0 • (1 : Matrix ι ι ℝ))) *ᵥ y) =
        y ⬝ᵥ (BP *ᵥ y) - y ⬝ᵥ (PD *ᵥ y) + lam0 * (y ⬝ᵥ y) := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    have e2 : y ⬝ᵥ ((LP * LPᵀ) *ᵥ y) = y ⬝ᵥ (BP *ᵥ y) + y ⬝ᵥ (ΔP *ᵥ y) := by
      rw [hfP, add_mulVec, dotProduct_add]
    rw [gram_qf] at e2
    rw [e1] at h1
    have h3 := dot_self_nonneg (LPᵀ *ᵥ y)
    have h4 := mul_le_mul_of_nonneg_right hlamc (dot_self_nonneg y)
    nlinarith
  have hPDnn : ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (PD *ᵥ y) := fun y =>
    (mul_nonneg hlamc0.le (dot_self_nonneg y)).trans (hPDlow y)
  have hPDpos : ∀ y : ι → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (PD *ᵥ y) := fun y hy =>
    (mul_pos hlamc0 (dot_self_pos hy)).trans_le (hPDlow y)
  -- the computed factor `R̂` certifies the pencil inequality
  have hη : 0 ≤ γ₂ * frobSq R + εM := add_nonneg (qfb_nonneg hΔM) (qfb_nonneg hM)
  have hSymB : ∀ y : ι → ℝ,
      y ⬝ᵥ (S *ᵥ y) + (Rᵀ *ᵥ y) ⬝ᵥ (Rᵀ *ᵥ y) ≤ UL * (y ⬝ᵥ (PD *ᵥ y)) := by
    intro y
    have h1 := abs_le.1 (hM y)
    have h2 := abs_le.1 (hΔM y)
    have e1 : y ⬝ᵥ ((M₀ - (μ₀ • PD - S)) *ᵥ y) =
        y ⬝ᵥ (M₀ *ᵥ y) - μ₀ * (y ⬝ᵥ (PD *ᵥ y)) + y ⬝ᵥ (S *ᵥ y) := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have e2 : y ⬝ᵥ ((R * Rᵀ) *ᵥ y) = y ⬝ᵥ (M₀ *ᵥ y) + y ⬝ᵥ (ΔM *ᵥ y) := by
      rw [hfR, add_mulVec, dotProduct_add]
    rw [gram_qf] at e2
    rw [e1] at h1
    have h5 := mul_le_mul_of_nonneg_left (hPDlow y) (div_nonneg hη hlamc0.le)
    have h5' : (γ₂ * frobSq R + εM) * (y ⬝ᵥ y) ≤
        (γ₂ * frobSq R + εM) / lamc * (y ⬝ᵥ (PD *ᵥ y)) := by
      calc (γ₂ * frobSq R + εM) * (y ⬝ᵥ y)
          = (γ₂ * frobSq R + εM) / lamc * (lamc * (y ⬝ᵥ y)) := by
            field_simp
        _ ≤ _ := h5
    have h6 := mul_le_mul_of_nonneg_right
      (show (γ₂ * frobSq R + εM) / lamc ≤ UL - μ₀ by linarith) (hPDnn y)
    linarith
  have hSymLt : ∀ y : ι → ℝ, y ≠ 0 → y ⬝ᵥ (S *ᵥ y) < UL * (y ⬝ᵥ (PD *ᵥ y)) := by
    intro y hy
    have h1 := hSymB y
    have h2 := dot_self_pos (chol_inj hR hy)
    linarith
  have hC2 : ∀ y : ι → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((UL • PD - S) *ᵥ y) := by
    intro y hy
    have e : y ⬝ᵥ ((UL • PD - S) *ᵥ y) = UL * (y ⬝ᵥ (PD *ᵥ y)) - y ⬝ᵥ (S *ᵥ y) := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [e]
    linarith [hSymLt y hy]
  -- transport to `P = D P_D D`
  have hPT : Pᵀ = P := by
    simp only [hP, transpose_mul, diagonal_transpose, hPD, Matrix.mul_assoc]
  have hDz : ∀ z : ι → ℝ, z ≠ 0 → diagonal d *ᵥ z ≠ 0 := by
    intro z hz h
    apply hz
    funext i
    have := congrFun h i
    rw [diag_mulVec] at this
    exact (mul_eq_zero.1 this).resolve_left (hd i).ne'
  have hqP : ∀ z : ι → ℝ, z ⬝ᵥ (P *ᵥ z) = (diagonal d *ᵥ z) ⬝ᵥ (PD *ᵥ (diagonal d *ᵥ z)) :=
    fun z => qf_conj d PD z z
  have hqW : ∀ z : ι → ℝ,
      z ⬝ᵥ (P *ᵥ (W *ᵥ z)) = (diagonal d *ᵥ z) ⬝ᵥ (S *ᵥ (diagonal d *ᵥ z)) := by
    intro z
    rw [qf_conj, hS, qf_sym PD (scaled d W) hPD, diag_scaled d hd W z]
  have hPpos : ∀ z : ι → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (P *ᵥ z) := fun z hz => by
    rw [hqP]
    exact hPDpos _ (hDz z hz)
  have hK : ∀ z : ι → ℝ, z ≠ 0 → z ⬝ᵥ (P *ᵥ (W *ᵥ z)) < UL * (z ⬝ᵥ (P *ᵥ z)) :=
    fun z hz => by
      rw [hqW, hqP]
      exact hSymLt _ (hDz z hz)
  have hKle : ∀ z : ι → ℝ, z ⬝ᵥ (P *ᵥ (W *ᵥ z)) ≤ UL * (z ⬝ᵥ (P *ᵥ z)) := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hK z hz).le
  -- the spectral abscissa
  have hC3 : specAbs W < UL := by
    obtain ⟨z, hz, hzre⟩ := Spectral.realizes (cplx W) (fun z : ℂ => z.re)
    obtain ⟨v, hv0, hv⟩ := Spectral.mem_vec.1 hz
    obtain ⟨ha, hb⟩ := eig_re_im W hv
    have hsum : (fun i => (v i).re) ⬝ᵥ (P *ᵥ (W *ᵥ fun i => (v i).re)) +
        (fun i => (v i).im) ⬝ᵥ (P *ᵥ (W *ᵥ fun i => (v i).im)) =
        z.re * ((fun i => (v i).re) ⬝ᵥ (P *ᵥ fun i => (v i).re) +
          (fun i => (v i).im) ⬝ᵥ (P *ᵥ fun i => (v i).im)) := by
      rw [ha, hb]
      simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [dot_mulVec_symm hPT (fun i => (v i).im) (fun i => (v i).re)]
      ring
    have hab : (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      apply hi
      apply Complex.ext
      · simpa using congrFun hcon.1 i
      · simpa using congrFun hcon.2 i
    have hre : z.re < UL := by
      by_contra hge
      push Not at hge
      have hPa := hKle (fun i => (v i).re)
      have hPb := hKle (fun i => (v i).im)
      have hna : 0 ≤ (fun i => (v i).re) ⬝ᵥ (P *ᵥ fun i => (v i).re) := by
        by_cases h0 : (fun i => (v i).re) = 0
        · rw [h0]; simp
        · exact (hPpos _ h0).le
      have hnb : 0 ≤ (fun i => (v i).im) ⬝ᵥ (P *ᵥ fun i => (v i).im) := by
        by_cases h0 : (fun i => (v i).im) = 0
        · rw [h0]; simp
        · exact (hPpos _ h0).le
      have hm := mul_le_mul_of_nonneg_right hge (add_nonneg hna hnb)
      rcases hab with h0 | h0
      · have := hK _ h0
        linarith
      · have := hK _ h0
        linarith
    exact lt_of_eq_of_lt hzre.symm hre
  refine ⟨?_, hC2, hC3, fun g τ hg hτ hgUL => ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hPT]
    · rw [star_trivial]
      exact hPpos z hz
  -- stability of the linear dynamics
  have hgU : g * UL ≤ 1 := by
    by_cases hU : 0 < UL
    · have := hgUL hU
      rw [le_div_iff₀ hU] at this
      linarith
    · push Not at hU
      nlinarith
  have hneg : ∀ z : ι → ℝ, z ≠ 0 → z ⬝ᵥ ((P * (-1 + g • W)) *ᵥ z) < 0 := by
    intro z hz
    have e : z ⬝ᵥ ((P * (-1 + g • W)) *ᵥ z) =
        -(z ⬝ᵥ (P *ᵥ z)) + g * (z ⬝ᵥ (P *ᵥ (W *ᵥ z))) := by
      rw [← mulVec_mulVec]
      simp only [add_mulVec, neg_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_neg,
        mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [e]
    have h1 := mul_lt_mul_of_pos_left (hK z hz) hg
    have h2 := hPpos z hz
    have h3 := mul_le_mul_of_nonneg_right hgU h2.le
    linarith
  refine ⟨hneg, ?_⟩
  obtain ⟨c, hc, hcb⟩ := unif_neg (P * (-1 + g • W)) P hneg hPpos
  obtain ⟨a, ha, hab⟩ := unif_neg (-P) 1
    (fun z hz => by
      rw [neg_mulVec, dotProduct_neg]
      linarith [hPpos z hz])
    (fun z hz => by
      rw [one_mulVec]
      exact dot_self_pos hz)
  obtain ⟨b, hb, hbb⟩ := unif_neg (-1) P
    (fun z hz => by
      rw [neg_mulVec, one_mulVec, dotProduct_neg]
      linarith [dot_self_pos hz])
    hPpos
  have hab0 : 0 < 1 / (a * b) := div_pos one_pos (mul_pos ha hb)
  refine ⟨Real.sqrt (1 / (a * b)), c / τ, Real.sqrt_pos.2 hab0, div_pos hc hτ,
    fun x hx t ht => ?_⟩
  have hap : ∀ v : ι → ℝ, applyAct (fun (_ : ι) s => g * s) v = g • v := by
    intro v
    funext i
    simp [applyAct]
  have hfield : ∀ v : ι → ℝ, field (fun _ => τ) W (fun _ s => g * s) 0 v =
      τ⁻¹ • ((-1 + g • W) *ᵥ v) := by
    intro v
    funext i
    simp only [field, hap, mulVec_smul, add_mulVec, neg_mulVec, one_mulVec, smul_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
  have hVc : ContinuousOn (fun r => x r ⬝ᵥ (P *ᵥ x r)) (Ici 0) :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).comp_continuousOn
      hx.1
  have hVd : ∀ r, 0 ≤ r → HasDerivWithinAt (fun r => x r ⬝ᵥ (P *ᵥ x r))
      ((τ⁻¹ • ((-1 + g • W) *ᵥ x r)) ⬝ᵥ (P *ᵥ x r) +
        x r ⬝ᵥ (P *ᵥ (τ⁻¹ • ((-1 + g • W) *ᵥ x r)))) (Ici r) r := by
    intro r hr
    have hd := hx.2 r hr
    rw [hfield] at hd
    exact qf_hasDeriv P hd
  have hV : x t ⬝ᵥ (P *ᵥ x t) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) * Real.exp (-(2 * (c / τ)) * t) := by
    refine decay_of_right_deriv hVc hVd (fun r hr => ?_) t ht
    rw [dot_mulVec_symm hPT (τ⁻¹ • _) (x r), mulVec_smul, dotProduct_smul, smul_eq_mul,
      mulVec_mulVec]
    have h1 := hcb (x r)
    have hτi : 0 ≤ 2 * τ⁻¹ := by positivity
    have e : -(2 * (c / τ)) * (x r ⬝ᵥ (P *ᵥ x r)) =
        2 * τ⁻¹ * (-c * (x r ⬝ᵥ (P *ᵥ x r))) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hτi
    linarith
  have hlow := hab (x t)
  rw [neg_mulVec, dotProduct_neg, one_mulVec] at hlow
  have hup := hbb (x 0)
  rw [neg_mulVec, one_mulVec, dotProduct_neg] at hup
  have hE := (Real.exp_pos (-(2 * (c / τ)) * t)).le
  have hX : x t ⬝ᵥ x t ≤ (1 / (a * b) * (x 0 ⬝ᵥ x 0)) * Real.exp (-(2 * (c / τ)) * t) := by
    have h1 : a * (x t ⬝ᵥ x t) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) * Real.exp (-(2 * (c / τ)) * t) := by
      linarith
    have h2 : x 0 ⬝ᵥ (P *ᵥ x 0) ≤ (x 0 ⬝ᵥ x 0) / b := by
      rw [le_div_iff₀ hb]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hE
    have e : 1 / (a * b) * (x 0 ⬝ᵥ x 0) * Real.exp (-(2 * (c / τ)) * t) =
        ((x 0 ⬝ᵥ x 0) / b * Real.exp (-(2 * (c / τ)) * t)) / a := by
      field_simp
    rw [e, le_div_iff₀ ha]
    linarith
  have hfin := sqrt_decay (mul_nonneg hab0.le (dot_self_nonneg (x 0))) hX
  rw [Real.sqrt_mul hab0.le] at hfin
  rw [nrm2, nrm2]
  linarith

end Rows

/-- Conditional peripheral equilibrium leakage for two equilibria of the peripheral block. -/
theorem thm4_2a_steady_proof {P Cn : Type*} [Fintype P] [DecidableEq P] [Fintype Cn]
    (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ) (hg : 0 < g) (φ : P → ℝ → ℝ)
    (hφ : SlopeBounded g φ) (d : P → ℝ) (hd : ∀ i, 0 < d i) (hcontr : g * muHat d WPP < 1)
    (IP x y : P → ℝ) (uC vC : Cn → ℝ)
    (hx : x = WPP *ᵥ applyAct φ x + WPC *ᵥ uC + IP)
    (hy : y = WPP *ᵥ applyAct φ y + WPC *ᵥ vC + IP) :
    nrm2 (fun i => d i * (applyAct φ x i - applyAct φ y i)) ≤
        g / (1 - g * muHat d WPP) * nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i) ∧
      nrm2 (fun i => d i * (x i - y i)) ≤
        (1 + g * nuHat d WPP / (1 - g * muHat d WPP)) *
          nrm2 (fun i => d i * (WPC *ᵥ (uC - vC)) i) := by
  set Du : P → ℝ := fun i => d i * (applyAct φ x i - applyAct φ y i) with hDu
  set Dz : P → ℝ := fun i => d i * (x i - y i) with hDz
  set rv : P → ℝ := fun i => d i * (WPC *ᵥ (uC - vC)) i with hrv
  have hz : ∀ i, x i - y i =
      (WPP *ᵥ fun j => applyAct φ x j - applyAct φ y j) i + (WPC *ᵥ (uC - vC)) i := by
    intro i
    have h1 := congrFun hx i
    have h2 := congrFun hy i
    simp only [Pi.add_apply] at h1 h2
    have e1 : (WPP *ᵥ fun j => applyAct φ x j - applyAct φ y j) =
        WPP *ᵥ applyAct φ x - WPP *ᵥ applyAct φ y := by
      rw [← mulVec_sub]; rfl
    rw [e1, mulVec_sub]
    simp only [Pi.sub_apply]
    linarith
  have hsplit : Dz = scaled d WPP *ᵥ Du + rv := by
    funext i
    have e := congrFun (scaled_mulVec d hd WPP fun j => applyAct φ x j - applyAct φ y j) i
    simp only [hDz, hrv, Pi.add_apply, hDu, e, hz i]
    ring
  have hkey : Du ⬝ᵥ Du ≤ g * (Du ⬝ᵥ Dz) := by
    simp only [hDu, hDz, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := (slope_facts hφ i (x i) (y i)).2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (d i))
    simp only [applyAct]
    nlinarith [h2]
  have hDuDz : Du ⬝ᵥ Dz ≤ muHat d WPP * (Du ⬝ᵥ Du) + nrm2 Du * nrm2 rv := by
    rw [hsplit, dotProduct_add]
    have h1 := qf_le_rayleighMax (symPart (scaled d WPP)) Du
    rw [qf_symPart] at h1
    exact add_le_add h1 (dot_le Du rv)
  have hgμ : 0 < 1 - g * muHat d WPP := by linarith
  have hA : nrm2 Du ≤ g / (1 - g * muHat d WPP) * nrm2 rv := by
    have h3 : (1 - g * muHat d WPP) * nrm2 Du ^ 2 ≤ g * (nrm2 Du * nrm2 rv) := by
      rw [nrm2_sq]
      have := mul_le_mul_of_nonneg_left hDuDz hg.le
      nlinarith [hkey, this]
    rw [div_mul_eq_mul_div, le_div_iff₀ hgμ]
    rcases (nrm2_nonneg Du).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul]
      exact mul_nonneg hg.le (nrm2_nonneg rv)
    · nlinarith [h3, hpos]
  refine ⟨hA, ?_⟩
  have hν0 := opNorm2_nonneg (scaled d WPP)
  calc nrm2 Dz = nrm2 (scaled d WPP *ᵥ Du + rv) := by rw [hsplit]
    _ ≤ nrm2 (scaled d WPP *ᵥ Du) + nrm2 rv := nrm2_add_le _ _
    _ ≤ nuHat d WPP * nrm2 Du + nrm2 rv := by
        have := nrm2_le_opNorm2 (scaled d WPP) Du
        rw [nuHat]
        linarith
    _ ≤ nuHat d WPP * (g / (1 - g * muHat d WPP) * nrm2 rv) + nrm2 rv := by
        have := mul_le_mul_of_nonneg_left hA hν0
        rw [nuHat]
        linarith
    _ = _ := by ring

end ConnectomeGain
