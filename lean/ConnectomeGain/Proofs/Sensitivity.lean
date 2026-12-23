-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import ConnectomeGain.Proofs.Perron
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Eigenvalue sensitivity, sparse perturbation bound, modular comparison, Clarke subgradient

* First-order drift of an eigenvalue under a single-neuron gain change (post- and pre-synaptic),
  and the conservation identity for these sensitivities.
* The sparse `k`-neuron first-order bound.
* Modular block-comparison stability via a Metzler comparison matrix.
* A Clarke subgradient of `x ↦ μ̂_{diag(e^x)}(W)`.
-/

@[expose] public section

open Matrix Filter Topology

namespace ConnectomeGain

namespace Sensitivity

/-! ## Generic quadratic-form and norm facts -/

section Generic

set_option linter.unusedSectionVars false

variable {m n : Type*} [Fintype m] [Fintype n]

theorem abs_le_one_of_unit {x : m → ℝ} (hx : x ⬝ᵥ x = 1) (i : m) : |x i| ≤ 1 := by
  have h : x i ^ 2 ≤ 1 := by
    rw [← hx, dotProduct]
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    simpa [sq] using this
  exact (sq_le_one_iff_abs_le_one _).mp h

theorem quad_le_sum_abs (H : Matrix m m ℝ) {x : m → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (H *ᵥ x) ≤ ∑ i, ∑ j, |H i j| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  calc x i * (H i j * x j) ≤ |x i * (H i j * x j)| := le_abs_self _
    _ = |x i| * (|H i j| * |x j|) := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (|H i j| * 1) := by
        gcongr
        · exact abs_le_one_of_unit hx i
        · exact abs_le_one_of_unit hx j
    _ = |H i j| := by ring

theorem rayleigh_bdd [DecidableEq m] (H : Matrix m m ℝ) :
    BddAbove ((fun x : m → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨∑ i, ∑ j, |H i j|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact quad_le_sum_abs H hx

theorem le_rayleigh [DecidableEq m] (H : Matrix m m ℝ) {x : m → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H :=
  le_csSup (rayleigh_bdd H) ⟨x, hx, rfl⟩

theorem quad_transpose (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem quad_symPart [DecidableEq m] (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (symPart M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [symPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, quad_transpose]
  simp only [smul_eq_mul]
  ring

theorem dot_self_nonneg (x : m → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Homogeneous Rayleigh bound: `xᵀ M x ≤ λ_max(sym M) ‖x‖²`. -/
theorem quad_le_rayleigh [DecidableEq m] (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ rayleighMax (symPart M) * (x ⬝ᵥ x) := by
  rcases eq_or_lt_of_le (dot_self_nonneg x) with h0 | hpos
  · have hx : x = 0 := dotProduct_self_eq_zero.mp h0.symm
    subst hx
    simp
  · set c := Real.sqrt (x ⬝ᵥ x) with hc
    have cpos : 0 < c := Real.sqrt_pos.mpr hpos
    have hcc : c * c = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
    have hunit : (c⁻¹ • x) ⬝ᵥ (c⁻¹ • x) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, ← hcc]
      simp only [smul_eq_mul]
      field_simp
    have h := le_rayleigh (symPart M) hunit
    rw [quad_symPart, mulVec_smul, dotProduct_smul, smul_dotProduct] at h
    simp only [smul_eq_mul] at h
    rw [← hcc]
    have h2 : x ⬝ᵥ (M *ᵥ x) = (c * c) * (c⁻¹ * (c⁻¹ * x ⬝ᵥ (M *ᵥ x))) := by
      field_simp
    rw [h2]
    have : 0 < c * c := mul_pos cpos cpos
    nlinarith

theorem nrm2_nonneg (x : n → ℝ) : 0 ≤ nrm2 x := Real.sqrt_nonneg _

theorem nrm2_sq (x : n → ℝ) : nrm2 x * nrm2 x = x ⬝ᵥ x := by
  have : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact Real.mul_self_sqrt this

theorem nrm2_smul (c : ℝ) (x : n → ℝ) : nrm2 (c • x) = |c| * nrm2 x := by
  have : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rw [nrm2, nrm2, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Cauchy–Schwarz for the dot product. -/
theorem dot_le_nrm2 (x y : n → ℝ) : x ⬝ᵥ y ≤ nrm2 x * nrm2 y := by
  have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    simpa [dotProduct, sq] using this
  have h1 : (x ⬝ᵥ y) ^ 2 ≤ (nrm2 x * nrm2 y) ^ 2 := by
    rw [mul_pow, sq (nrm2 x), sq (nrm2 y), nrm2_sq, nrm2_sq]
    exact hcs
  exact (abs_le_of_sq_le_sq' h1 (mul_nonneg (nrm2_nonneg x) (nrm2_nonneg y))).2

theorem opNorm2_bdd (A : Matrix m n ℝ) :
    BddAbove ((fun x : n → ℝ => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨Real.sqrt (∑ i, (∑ j, |A i j|) ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply Real.sqrt_le_sqrt
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow : |(A *ᵥ x) i| ≤ ∑ j, |A i j| := by
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    calc |A i j| * |x j| ≤ |A i j| * 1 :=
          mul_le_mul_of_nonneg_left (abs_le_one_of_unit hx j) (abs_nonneg _)
      _ = |A i j| := mul_one _
  rw [← sq]
  exact sq_le_sq' (abs_le.mp hrow).1 (abs_le.mp hrow).2

theorem opNorm2_nonneg (A : Matrix m n ℝ) : 0 ≤ opNorm2 A :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact nrm2_nonneg _)

/-- `‖A x‖₂ ≤ ‖A‖₂ ‖x‖₂`. -/
theorem nrm2_mulVec_le (A : Matrix m n ℝ) (x : n → ℝ) : nrm2 (A *ᵥ x) ≤ opNorm2 A * nrm2 x := by
  rcases eq_or_lt_of_le (dot_self_nonneg x) with h0 | hpos
  · have hx : x = 0 := dotProduct_self_eq_zero.mp h0.symm
    subst hx
    simp [nrm2]
  · set c := nrm2 x with hc
    have cpos : 0 < c := Real.sqrt_pos.mpr hpos
    have hcc : c * c = x ⬝ᵥ x := nrm2_sq x
    have hunit : (c⁻¹ • x) ⬝ᵥ (c⁻¹ • x) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, ← hcc]
      simp only [smul_eq_mul]
      field_simp
    have h : nrm2 (A *ᵥ (c⁻¹ • x)) ≤ opNorm2 A := le_csSup (opNorm2_bdd A) ⟨c⁻¹ • x, hunit, rfl⟩
    rw [mulVec_smul, nrm2_smul, abs_of_pos (inv_pos.mpr cpos)] at h
    calc nrm2 (A *ᵥ x) = c * (c⁻¹ * nrm2 (A *ᵥ x)) := by field_simp
      _ ≤ c * opNorm2 A := mul_le_mul_of_nonneg_left h cpos.le
      _ = opNorm2 A * c := mul_comm _ _

theorem rayleighMax_empty [DecidableEq m] [IsEmpty m] (H : Matrix m m ℝ) : rayleighMax H = 0 := by
  simp [rayleighMax]

end Generic

end Sensitivity

/-! ## Sparse `k`-neuron bound -/

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem thm3_2_sparse_proof (a δ : ι → ℝ) (δmax : ℝ) (hδmax : 0 ≤ δmax) (k : ℕ) (S : Finset ι)
    (hS : S.card ≤ k) (hδ : ∀ i ∈ S, |δ i| ≤ δmax) :
    |∑ i ∈ S, δ i * a i| ≤ δmax * topKSum (fun i => |a i|) k := by
  have hbdd : BddAbove ((fun T : Finset ι => ∑ i ∈ T, |a i|) '' {T | T.card ≤ k}) :=
    (Set.toFinite _).bddAbove
  have hle : ∑ i ∈ S, |a i| ≤ topKSum (fun i => |a i|) k :=
    le_csSup hbdd ⟨S, hS, rfl⟩
  calc |∑ i ∈ S, δ i * a i| ≤ ∑ i ∈ S, |δ i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, δmax * |a i| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hδ i hi) (abs_nonneg _)
    _ = δmax * ∑ i ∈ S, |a i| := by rw [Finset.mul_sum]
    _ ≤ δmax * topKSum (fun i => |a i|) k := mul_le_mul_of_nonneg_left hle hδmax

/-! ## Eigenvalue sensitivity -/

namespace Sensitivity

/-- The common first-order step: if `λ₁ p(ε) + ε h(ε) = λ(ε) p(ε)` near `0`, with `p(0) ≠ 0`,
then `λ'(0) = h(0)/p(0)`. -/
theorem drift_core (lam1 : ℂ) (lam p h : ℝ → ℂ) (lam' p' h' : ℂ)
    (hlam : HasDerivAt lam lam' 0) (hp : HasDerivAt p p' 0) (hh : HasDerivAt h h' 0)
    (hlam0 : lam 0 = lam1) (hp0 : p 0 ≠ 0)
    (heq : ∀ᶠ ε in 𝓝 (0 : ℝ), lam1 * p ε + (ε : ℂ) * h ε = lam ε * p ε) :
    lam' = h 0 / p 0 := by
  have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hΦ : HasDerivAt (fun ε => lam1 * p ε + (ε : ℂ) * h ε)
      (lam1 * p' + (1 * h 0 + ((0 : ℝ) : ℂ) * h')) 0 :=
    (hp.const_mul lam1).add (hid.fun_mul hh)
  have hΨ : HasDerivAt (fun ε => lam ε * p ε) (lam' * p 0 + lam 0 * p') 0 :=
    hlam.fun_mul hp
  have hΦ' := hΦ.congr_of_eventuallyEq (heq.mono fun ε hε => hε.symm)
  have := hΨ.unique hΦ'
  rw [hlam0] at this
  simp only [Complex.ofReal_zero, zero_mul, add_zero, one_mul] at this
  rw [eq_div_iff hp0]
  linear_combination this

theorem dot_hasDerivAt (u : ι → ℂ) (vec : ℝ → ι → ℂ) (vec' : ι → ℂ)
    (hvec : HasDerivAt vec vec' 0) :
    HasDerivAt (fun ε => u ⬝ᵥ vec ε) (u ⬝ᵥ vec') 0 := by
  have hj := hasDerivAt_pi.mp hvec
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hj j).const_mul (u j)

theorem mulVec_hasDerivAt (A : Matrix ι ι ℂ) (vec : ℝ → ι → ℂ) (vec' : ι → ℂ)
    (hvec : HasDerivAt vec vec' 0) (i : ι) :
    HasDerivAt (fun ε => (A *ᵥ vec ε) i) ((A *ᵥ vec') i) 0 := by
  simp only [mulVec]
  exact dot_hasDerivAt _ vec vec' hvec

theorem left_eig_dot (W : Matrix ι ι ℝ) (lam1 : ℂ) (u : ι → ℂ)
    (hu : (cplx W)ᵀ *ᵥ u = lam1 • u) (y : ι → ℂ) :
    u ⬝ᵥ (cplx W *ᵥ y) = lam1 * (u ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hu, smul_dotProduct, smul_eq_mul]

theorem dot_diag_gain (u z : ι → ℂ) (i : ι) (ε : ℝ) :
    u ⬝ᵥ (fun k => ((((1 : ι → ℝ) + ε • (Pi.single i 1 : ι → ℝ) : ι → ℝ) k : ℝ) : ℂ) * z k) =
      u ⬝ᵥ z + (ε : ℂ) * (u i * z i) := by
  simp only [dotProduct, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, add_mul, one_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro b _ hb
    simp [hb]
  · simp

theorem cplx_diag_mul (d : ι → ℝ) (W : Matrix ι ι ℝ) (y : ι → ℂ) :
    cplx (diagonal d * W) *ᵥ y = fun k => ((d k : ℝ) : ℂ) * (cplx W *ᵥ y) k := by
  rw [Spectral.cplx_mul, Spectral.cplx_diag, ← mulVec_mulVec, diagC]
  ext k
  rw [mulVec_diagonal]

theorem cplx_mul_diag (d : ι → ℝ) (W : Matrix ι ι ℝ) (y : ι → ℂ) :
    cplx (W * diagonal d) *ᵥ y = cplx W *ᵥ (fun k => ((d k : ℝ) : ℂ) * y k) := by
  rw [Spectral.cplx_mul, Spectral.cplx_diag, ← mulVec_mulVec, diagC]
  congr 1
  ext k
  rw [mulVec_diagonal]

end Sensitivity

open Sensitivity in
theorem thm3_1_sensitivity_proof (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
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
    (lam1.re = specAbs W → ∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re = specAbs W) := by
  have hsum : ∑ i, lam1 * u i * v i / (u ⬝ᵥ v) = lam1 := by
    rw [← Finset.sum_div]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← dotProduct, mul_div_assoc, div_self huv, mul_one]
  refine ⟨?_, ?_, hsum, ?_⟩
  · intro i lam vec lam' vec' hlam hvec hlam0 hvec0 hev
    have hp0 : (fun ε => u ⬝ᵥ vec ε) 0 ≠ 0 := by simpa [hvec0] using huv
    have h := drift_core lam1 lam (fun ε => u ⬝ᵥ vec ε)
      (fun ε => u i * (cplx W *ᵥ vec ε) i) lam' (u ⬝ᵥ vec')
      (u i * (cplx W *ᵥ vec') i) hlam (dot_hasDerivAt u vec vec' hvec)
      ((mulVec_hasDerivAt (cplx W) vec vec' hvec i).const_mul (u i)) hlam0 hp0 ?_
    · rw [h]
      simp only [hvec0, hv, Pi.smul_apply, smul_eq_mul]
      ring
    · filter_upwards [hev] with ε hε
      have e1 := congrArg (fun y => u ⬝ᵥ y) hε
      rw [cplx_diag_mul, dot_diag_gain, left_eig_dot W lam1 u hu, dotProduct_smul,
        smul_eq_mul] at e1
      exact e1
  · intro i lam vec lam' vec' hlam hvec hlam0 hvec0 hev
    have hp0 : (fun ε => u ⬝ᵥ vec ε) 0 ≠ 0 := by simpa [hvec0] using huv
    have hvi : HasDerivAt (fun ε => vec ε i) (vec' i) 0 := hasDerivAt_pi.mp hvec i
    have h := drift_core lam1 lam (fun ε => u ⬝ᵥ vec ε)
      (fun ε => lam1 * (u i * vec ε i)) lam' (u ⬝ᵥ vec')
      (lam1 * (u i * vec' i)) hlam (dot_hasDerivAt u vec vec' hvec)
      ((hvi.const_mul (u i)).const_mul lam1) hlam0 hp0 ?_
    · rw [h]
      simp only [hvec0]
      ring
    · filter_upwards [hev] with ε hε
      have e1 := congrArg (fun y => u ⬝ᵥ y) hε
      rw [cplx_mul_diag, left_eig_dot W lam1 u hu, dot_diag_gain, dotProduct_smul,
        smul_eq_mul] at e1
      linear_combination e1
  · intro hre
    rw [← Complex.re_sum, hsum, hre]

/-! ## Clarke subgradient of `x ↦ μ̂_{diag(e^x)}(W)` -/

namespace Sensitivity

/-- A differentiable minorant touching `f` at `x` gives a lower bound on Clarke's directional
derivative of `f` at `x`. -/
theorem clarke_ge_of_minorant (f fv : (ι → ℝ) → ℝ) (x w : ι → ℝ) (D : ℝ)
    (hle : ∀ y, fv y ≤ f y) (heq : fv x = f x)
    (hder : HasDerivAt (fun t : ℝ => fv (x + t • w)) D 0) :
    ((D : ℝ) : EReal) ≤ clarkeDirDeriv f x w := by
  set G : ℝ → ℝ := fun t => fv (x + t • w) with hG
  have hG0 : G 0 = f x := by simp [hG, heq]
  have hslope : Tendsto (fun t : ℝ => (G t - G 0) / t) (𝓝[>] 0) (𝓝 D) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hder
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ (fun t ht => Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
    refine (h.mono_left hmono).congr (fun t => ?_)
    rw [slope_def_field, sub_zero]
  have hlim : limsup (fun t : ℝ => (((G t - G 0) / t : ℝ) : EReal)) (𝓝[>] 0) = (D : EReal) :=
    ((continuous_coe_real_ereal.tendsto D).comp hslope).limsup_eq
  have hmap : Tendsto (fun t : ℝ => (x, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  unfold clarkeDirDeriv
  rw [← hlim]
  calc limsup (fun t : ℝ => (((G t - G 0) / t : ℝ) : EReal)) (𝓝[>] 0)
      ≤ limsup ((fun p : (ι → ℝ) × ℝ => (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal)) ∘
          (fun t : ℝ => (x, t))) (𝓝[>] 0) := by
        refine limsup_le_limsup ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        simp only [Function.comp_apply, EReal.coe_le_coe_iff]
        rw [hG0]
        exact div_le_div_of_nonneg_right (by linarith [hle (x + t • w)]) ht'.le
    _ ≤ _ := by
        rw [limsup_comp]
        exact limsup_le_limsup_of_le hmap

/-- The test function `y ↦ vᵀ (D W D⁻¹) v`, `D = diag(e^y)`. -/
noncomputable def testFn (W : Matrix ι ι ℝ) (v y : ι → ℝ) : ℝ :=
  v ⬝ᵥ (scaled (fun i => Real.exp (y i)) W *ᵥ v)

theorem testFn_le (W : Matrix ι ι ℝ) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) (y : ι → ℝ) :
    testFn W v y ≤ muHat (fun i => Real.exp (y i)) W := by
  unfold testFn muHat
  rw [← quad_symPart]
  exact le_rayleigh _ hv

theorem testFn_line (W : Matrix ι ι ℝ) (v x w : ι → ℝ) (t : ℝ) :
    testFn W v (x + t • w) =
      ∑ k, ∑ j, v k * v j * W k j * Real.exp ((x k - x j) + t * (w k - w j)) := by
  simp only [testFn, dotProduct, mulVec, scaled, scaledRect, Finset.mul_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show x k - x j + t * (w k - w j) = (x k + t * w k) - (x j + t * w j) by ring, Real.exp_sub]
  ring

theorem testFn_line_deriv (W : Matrix ι ι ℝ) (v x w : ι → ℝ) :
    HasDerivAt (fun t : ℝ => testFn W v (x + t • w))
      (∑ k, ∑ j, v k * v j * W k j * (Real.exp (x k - x j) * (w k - w j))) 0 := by
  have hfun : (fun t : ℝ => testFn W v (x + t • w)) =
      fun t => ∑ k, ∑ j, v k * v j * W k j * Real.exp ((x k - x j) + t * (w k - w j)) :=
    funext (testFn_line W v x w)
  rw [hfun]
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
  convert (((hasDerivAt_mul_const (x := (0 : ℝ)) (w k - w j)).const_add (x k - x j)).exp).const_mul
    (v k * v j * W k j) using 1
  simp

theorem testFn_grad (W : Matrix ι ι ℝ) (v x w : ι → ℝ) :
    ∑ k, ∑ j, v k * v j * W k j * (Real.exp (x k - x j) * (w k - w j)) =
      (fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
        ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)) ⬝ᵥ w := by
  set S := scaled (fun i => Real.exp (x i)) W with hS
  have e1 : (fun k => v k * ((S *ᵥ v) k - (Sᵀ *ᵥ v) k)) ⬝ᵥ w =
      ∑ k, ∑ j, v k * S k j * v j * w k - ∑ k, ∑ j, v k * S j k * v j * w k := by
    simp only [dotProduct, mulVec, transpose_apply, mul_sub, sub_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ k, ∑ j, v k * S j k * v j * w k = ∑ k, ∑ j, v j * S k j * v k * w j :=
    Finset.sum_comm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hS, scaled, scaledRect, Real.exp_sub]
  ring

end Sensitivity

open Sensitivity in
theorem thm1_5_clarke_subgradient_proof [Nonempty ι] (W : Matrix ι ι ℝ) (x v : ι → ℝ)
    (hv : v ⬝ᵥ v = 1)
    (htop : symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v =
      muHat (fun i => Real.exp (x i)) W • v) :
    IsClarkeSubgradient (fun y : ι → ℝ => muHat (fun i => Real.exp (y i)) W) x
      (fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
        ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)) := by
  intro w
  have heq : testFn W v x = muHat (fun i => Real.exp (x i)) W := by
    unfold testFn
    rw [← quad_symPart, htop, dotProduct_smul, hv, smul_eq_mul, mul_one]
  rw [← testFn_grad]
  exact clarke_ge_of_minorant (fun y : ι → ℝ => muHat (fun i => Real.exp (y i)) W) (testFn W v)
    x w _ (testFn_le W v hv) heq (testFn_line_deriv W v x w)

/-! ## Modular block-comparison stability -/

namespace Sensitivity

/-- A Metzler Hurwitz matrix `C` has positive vectors `r`, `ℓ` with `C r = Cᵀ ℓ = -s 𝟙`,
`s > 0`. -/
theorem metzler_pos_vectors [Nonempty κ] (C : Matrix κ κ ℝ) (hoff : ∀ a b, a ≠ b → 0 ≤ C a b)
    (hHur : IsHurwitz C) :
    ∃ s : ℝ, 0 < s ∧ ∃ r ℓ : κ → ℝ, (∀ a, 0 < r a) ∧ (∀ a, 0 < ℓ a) ∧
      (∀ a, (C *ᵥ r) a = -s) ∧ (∀ a, (Cᵀ *ᵥ ℓ) a = -s) := by
  set s : ℝ := 1 + ∑ a, |C a a| with hs
  have spos : 0 < s := by positivity
  have hsa : ∀ a, -C a a ≤ s := fun a => by
    have h1 : |C a a| ≤ ∑ a, |C a a| :=
      Finset.single_le_sum (f := fun a => |C a a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := neg_le_abs (C a a)
    linarith
  set B : Matrix κ κ ℝ := C + s • 1 with hB
  have hBnn : ∀ a b, 0 ≤ B a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [hB, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      linarith [hsa a]
    · simp only [hB, Matrix.add_apply, Matrix.smul_apply, one_apply_ne hab, smul_eq_mul, mul_zero,
        add_zero]
      exact hoff a b hab
  have hBTnn : ∀ a b, 0 ≤ Bᵀ a b := fun a b => hBnn b a
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) (1 / s), (1 - t • B).det ≠ 0 := by
    rintro t ⟨ht0, hts⟩ hdet0
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · subst h0
      simp at hdet0
    · have hmem : t⁻¹ ∈ spectrum ℝ B := (Spectral.inv_mem hpos.ne').mpr hdet0
      have hmemC : t⁻¹ - s ∈ spectrum ℝ C := by
        rw [Spectral.mem_det] at hmem ⊢
        have e : (t⁻¹ - s) • (1 : Matrix κ κ ℝ) - C = t⁻¹ • 1 - B := by
          rw [hB, sub_smul]
          abel
        rw [e]
        exact hmem
      have hneg := hHur _ (Spectral.real_mem.mpr hmemC)
      simp only [Complex.ofReal_re] at hneg
      have hst : s ≤ t⁻¹ := by
        rw [le_inv_comm₀ spos hpos]
        simpa [one_div] using hts
      linarith
  have hdetT : ∀ t ∈ Set.Icc (0 : ℝ) (1 / s), (1 - t • Bᵀ).det ≠ 0 := by
    intro t ht
    rw [show (1 : Matrix κ κ ℝ) - t • Bᵀ = (1 - t • B)ᵀ by
      rw [transpose_sub, transpose_one, transpose_smul], det_transpose]
    exact hdet t ht
  obtain ⟨r, hr, hreq⟩ := Spectral.positive_resolvent B hBnn (1 / s) (by positivity) hdet
  obtain ⟨ℓ, hl, hleq⟩ := Spectral.positive_resolvent Bᵀ hBTnn (1 / s) (by positivity) hdetT
  refine ⟨s, spos, r, ℓ, hr, hl, fun a => ?_, fun a => ?_⟩
  · have h1 := hreq a
    have h2 : (B *ᵥ r) a = (C *ᵥ r) a + s * r a := by
      simp [hB, add_mulVec, smul_mulVec]
    rw [h2] at h1
    field_simp at h1
    linarith
  · have h1 := hleq a
    have h2 : (Bᵀ *ᵥ ℓ) a = (Cᵀ *ᵥ ℓ) a + s * ℓ a := by
      simp [hB, transpose_add, transpose_smul, add_mulVec, smul_mulVec]
    rw [h2] at h1
    field_simp at h1
    linarith

/-- Quadratic Lyapunov bound for a Metzler Hurwitz matrix: weights `ω > 0` and `η > 0` with
`∑ ω_a C_ab y_a y_b ≤ -η ∑ ω_a y_a²` for every `y`. -/
theorem metzler_quad [Nonempty κ] (C : Matrix κ κ ℝ) (hoff : ∀ a b, a ≠ b → 0 ≤ C a b)
    (hHur : IsHurwitz C) :
    ∃ ω : κ → ℝ, (∀ a, 0 < ω a) ∧ ∃ η : ℝ, 0 < η ∧ ∀ y : κ → ℝ,
      ∑ a, ∑ b, ω a * C a b * y a * y b ≤ -η * ∑ a, ω a * y a ^ 2 := by
  obtain ⟨s, spos, r, ℓ, hr, hl, hCr, hCl⟩ := metzler_pos_vectors C hoff hHur
  set R := ∑ a, r a with hR
  have hRpos : 0 < R := Finset.sum_pos (fun a _ => hr a) Finset.univ_nonempty
  have hrR : ∀ a, r a ≤ R := fun a =>
    Finset.single_le_sum (f := r) (fun b _ => (hr b).le) (Finset.mem_univ a)
  refine ⟨fun a => ℓ a / r a, fun a => div_pos (hl a) (hr a), s / (2 * R), by positivity,
    fun y => ?_⟩
  have hterm : ∀ a b, ℓ a / r a * C a b * y a * y b ≤
      1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C a b * r b) +
        1 / 2 * (y b ^ 2 / r b) * (C a b * ℓ a) := by
    intro a b
    have hra := hr a
    have hrb := hr b
    have hla := hl a
    have key : 1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C a b * r b) +
        1 / 2 * (y b ^ 2 / r b) * (C a b * ℓ a) - ℓ a / r a * C a b * y a * y b =
        C a b * ℓ a / (2 * r a ^ 2 * r b) * (r b * y a - r a * y b) ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ C a b * ℓ a / (2 * r a ^ 2 * r b) * (r b * y a - r a * y b) ^ 2 := by
      by_cases hab : a = b
      · subst hab
        simp
      · exact mul_nonneg (div_nonneg (mul_nonneg (hoff a b hab) hla.le) (by positivity))
          (sq_nonneg _)
    linarith
  have hsplit : ∑ a, ∑ b, (1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C a b * r b) +
        1 / 2 * (y b ^ 2 / r b) * (C a b * ℓ a)) =
      ∑ a, 1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C *ᵥ r) a +
        ∑ b, 1 / 2 * (y b ^ 2 / r b) * (Cᵀ *ᵥ ℓ) b := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · simp only [mulVec, dotProduct, Finset.mul_sum]
    · rw [Finset.sum_comm]
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  have h1 : ∑ b, 1 / 2 * (y b ^ 2 / r b) * (Cᵀ *ᵥ ℓ) b ≤ 0 := by
    refine Finset.sum_nonpos fun b _ => ?_
    rw [hCl b]
    have : 0 ≤ y b ^ 2 / r b := div_nonneg (sq_nonneg _) (hr b).le
    nlinarith
  have h2 : ∑ a, 1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C *ᵥ r) a ≤
      -(s / (2 * R)) * ∑ a, ℓ a / r a * y a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hCr a]
    have hω : 0 ≤ ℓ a / r a * y a ^ 2 := mul_nonneg (div_nonneg (hl a).le (hr a).le) (sq_nonneg _)
    have hinv : 1 / R ≤ 1 / r a := one_div_le_one_div_of_le (hr a) (hrR a)
    calc 1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * -s = -(s / 2) * (1 / r a) * (ℓ a / r a * y a ^ 2) := by
          ring
      _ ≤ -(s / 2) * (1 / R) * (ℓ a / r a * y a ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hω
          exact mul_le_mul_of_nonpos_left hinv (by linarith)
      _ = -(s / (2 * R)) * (ℓ a / r a * y a ^ 2) := by
          field_simp
  calc ∑ a, ∑ b, ℓ a / r a * C a b * y a * y b
      ≤ ∑ a, ∑ b, (1 / 2 * (y a ^ 2 / r a * (ℓ a / r a)) * (C a b * r b) +
        1 / 2 * (y b ^ 2 / r b) * (C a b * ℓ a)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ ≤ -(s / (2 * R)) * ∑ a, ℓ a / r a * y a ^ 2 := by
        rw [hsplit]
        linarith

theorem fiber_double_sum (blk : ι → κ) (F : ι → ι → ℝ) :
    ∑ i, ∑ j, F i j =
      ∑ a, ∑ b, ∑ i : {i // blk i = a}, ∑ j : {j // blk j = b}, F i j := by
  rw [← Fintype.sum_fiberwise blk (fun i => ∑ j, F i j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ i : {i // blk i = a}, ∑ j, F i j
      = ∑ i : {i // blk i = a}, ∑ b, ∑ j : {j // blk j = b}, F i j :=
        Finset.sum_congr rfl fun i _ => (Fintype.sum_fiberwise blk (F i)).symm
    _ = _ := Finset.sum_comm

/-- Block decomposition of the quadratic form of `D_glob W D_glob⁻¹`,
`D_glob = diag(√ω_{blk i} d_i)`, in the module coordinates `p_a = z_a/√ω_a`. -/
theorem decomp_quad (W : Matrix ι ι ℝ) (blk : ι → κ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ω : κ → ℝ) (hω : ∀ a, 0 < ω a) (z : ι → ℝ) :
    z ⬝ᵥ (scaled (fun i => Real.sqrt (ω (blk i)) * d i) W *ᵥ z) =
      ∑ a, ∑ b, ω a * ((fun i : {i // blk i = a} => z i / Real.sqrt (ω a)) ⬝ᵥ
        (scaledRect (fun i : {i // blk i = a} => d i)
          (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun j : {j // blk j = b} => (j : ι)))
          (fun j : {j // blk j = b} => d j) *ᵥ
            (fun j : {j // blk j = b} => z j / Real.sqrt (ω b)))) := by
  calc z ⬝ᵥ (scaled (fun i => Real.sqrt (ω (blk i)) * d i) W *ᵥ z)
      = ∑ i, ∑ j, z i * (Real.sqrt (ω (blk i)) * d i * W i j /
          (Real.sqrt (ω (blk j)) * d j) * z j) := by
        simp only [dotProduct, mulVec, scaled, scaledRect, Finset.mul_sum]
    _ = _ := fiber_double_sum blk _
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [dotProduct, mulVec, scaledRect, submatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [i.2, j.2]
        have hsa : Real.sqrt (ω a) * Real.sqrt (ω a) = ω a := Real.mul_self_sqrt (hω a).le
        have hsa0 : Real.sqrt (ω a) ≠ 0 := (Real.sqrt_pos.mpr (hω a)).ne'
        have hsb0 : Real.sqrt (ω b) ≠ 0 := (Real.sqrt_pos.mpr (hω b)).ne'
        have hdi : d i ≠ 0 := (hd i).ne'
        have hdj : d j ≠ 0 := (hd j).ne'
        generalize Real.sqrt (ω a) = sa at hsa hsa0 ⊢
        generalize Real.sqrt (ω b) = sb at hsb0 ⊢
        rw [← hsa]
        field_simp

theorem decomp_norm (blk : ι → κ) (ω : κ → ℝ) (hω : ∀ a, 0 < ω a) (z : ι → ℝ) :
    z ⬝ᵥ z = ∑ a, ω a * ((fun i : {i // blk i = a} => z i / Real.sqrt (ω a)) ⬝ᵥ
      (fun i : {i // blk i = a} => z i / Real.sqrt (ω a))) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [← Fintype.sum_fiberwise blk (fun i => z i * z i)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  have hsa : Real.sqrt (ω a) * Real.sqrt (ω a) = ω a := Real.mul_self_sqrt (hω a).le
  have hsa0 : Real.sqrt (ω a) ≠ 0 := (Real.sqrt_pos.mpr (hω a)).ne'
  generalize Real.sqrt (ω a) = sa at hsa hsa0 ⊢
  rw [← hsa]
  field_simp

theorem muDiag_le (W : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    muDiag W ≤ muHat d W := by
  refine csInf_le ?_ ⟨d, hd, rfl⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨d', _, rfl⟩
    simp [muHat, rayleighMax_empty]
  · refine ⟨W i0 i0, ?_⟩
    rintro _ ⟨d', hd', rfl⟩
    have hunit : (Pi.single i0 1 : ι → ℝ) ⬝ᵥ Pi.single i0 1 = 1 := by simp
    have h := le_rayleigh (symPart (scaled d' W)) hunit
    rw [quad_symPart] at h
    have e : (Pi.single i0 1 : ι → ℝ) ⬝ᵥ (scaled d' W *ᵥ Pi.single i0 1) = W i0 i0 := by
      simp [scaled, scaledRect, (hd' i0).ne']
    rw [e] at h
    exact h

end Sensitivity

open Sensitivity in
theorem thm4_1_modular_proof (W : Matrix ι ι ℝ) (blk : ι → κ) (g : ℝ) (hg : 0 < g) (d : ι → ℝ)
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
      muHat (fun i => Real.sqrt (ω (blk i)) * d i) W < g⁻¹ ∧ muDiag W < g⁻¹ := by
  have hginv : 0 < g⁻¹ := inv_pos.mpr hg
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
    · rw [muHat, rayleighMax_empty]
      exact hginv
    · calc muDiag W ≤ muHat (fun _ => 1) W := muDiag_le W _ (fun _ => one_pos)
        _ = 0 := by rw [muHat, rayleighMax_empty]
        _ < g⁻¹ := hginv
  have : Nonempty κ := ⟨blk i0⟩
  have hoff : ∀ a b, a ≠ b → 0 ≤ C a b := fun a b hab => (hCoff a b hab) ▸ opNorm2_nonneg _
  obtain ⟨ω, hω, η, hη, hQ⟩ := metzler_quad C hoff hHur
  have hbound : ∀ z : ι → ℝ,
      z ⬝ᵥ (scaled (fun i => Real.sqrt (ω (blk i)) * d i) W *ᵥ z) ≤ (g⁻¹ - η) * (z ⬝ᵥ z) := by
    intro z
    set p : (a : κ) → {i // blk i = a} → ℝ := fun a i => z i / Real.sqrt (ω a) with hp
    set y : κ → ℝ := fun a => nrm2 (p a) with hy
    have hT : ∀ a b, p a ⬝ᵥ (scaledRect (fun i : {i // blk i = a} => d i)
          (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun j : {j // blk j = b} => (j : ι)))
          (fun j : {j // blk j = b} => d j) *ᵥ p b) ≤
        (C a b + if a = b then g⁻¹ else 0) * y a * y b := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        have h1 := quad_le_rayleigh (scaledRect (fun i : {i // blk i = a} => d i)
          (W.submatrix (fun i : {i // blk i = a} => (i : ι)) (fun j : {j // blk j = a} => (j : ι)))
          (fun j : {j // blk j = a} => d j)) (p a)
        have e : rayleighMax (symPart (scaledRect (fun i : {i // blk i = a} => d i)
            (W.submatrix (fun i : {i // blk i = a} => (i : ι))
              (fun j : {j // blk j = a} => (j : ι)))
            (fun j : {j // blk j = a} => d j))) =
            muHat (fun i : {i // blk i = a} => d i)
              (W.submatrix (fun i : {i // blk i = a} => (i : ι))
                (fun i : {i // blk i = a} => (i : ι))) := rfl
        have e2 : muHat (fun i : {i // blk i = a} => d i)
              (W.submatrix (fun i : {i // blk i = a} => (i : ι))
                (fun i : {i // blk i = a} => (i : ι))) = C a a + g⁻¹ := by
          rw [hCdiag a]
          ring
        rw [e, e2, ← nrm2_sq] at h1
        calc _ ≤ _ := h1
          _ = (C a a + g⁻¹) * y a * y a := by rw [hy]; ring
      · simp only [hab, ite_false, add_zero]
        calc _ ≤ nrm2 (p a) * nrm2 (scaledRect (fun i : {i // blk i = a} => d i)
              (W.submatrix (fun i : {i // blk i = a} => (i : ι))
                (fun j : {j // blk j = b} => (j : ι)))
              (fun j : {j // blk j = b} => d j) *ᵥ p b) := dot_le_nrm2 _ _
          _ ≤ nrm2 (p a) * (opNorm2 (scaledRect (fun i : {i // blk i = a} => d i)
              (W.submatrix (fun i : {i // blk i = a} => (i : ι))
                (fun j : {j // blk j = b} => (j : ι)))
              (fun j : {j // blk j = b} => d j)) * nrm2 (p b)) :=
            mul_le_mul_of_nonneg_left (nrm2_mulVec_le _ _) (nrm2_nonneg _)
          _ = C a b * y a * y b := by rw [hCoff a b hab, hy]; ring
    have hnorm : z ⬝ᵥ z = ∑ a, ω a * y a ^ 2 := by
      rw [decomp_norm blk ω hω z]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hy, sq, nrm2_sq]
    have hsplit : ∀ a b, ω a * ((C a b + if a = b then g⁻¹ else 0) * y a * y b) =
        ω a * C a b * y a * y b + (if a = b then ω a * g⁻¹ * y a * y b else 0) := by
      intro a b
      split_ifs <;> ring
    rw [decomp_quad W blk d hd ω hω z]
    calc _ ≤ ∑ a, ∑ b, ω a * ((C a b + if a = b then g⁻¹ else 0) * y a * y b) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hT a b) (hω a).le
      _ = ∑ a, ∑ b, ω a * C a b * y a * y b + g⁻¹ * ∑ a, ω a * y a ^ 2 := by
          simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ -η * ∑ a, ω a * y a ^ 2 + g⁻¹ * ∑ a, ω a * y a ^ 2 := by linarith [hQ y]
      _ = (g⁻¹ - η) * (z ⬝ᵥ z) := by rw [hnorm]; ring
  have hmu : muHat (fun i => Real.sqrt (ω (blk i)) * d i) W ≤ g⁻¹ - η := by
    unfold muHat rayleighMax
    refine csSup_le ⟨_, ⟨Pi.single i0 1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only
    rw [quad_symPart]
    have := hbound z
    rw [hz, mul_one] at this
    exact this
  refine ⟨ω, hω, by linarith, ?_⟩
  calc muDiag W ≤ muHat (fun i => Real.sqrt (ω (blk i)) * d i) W :=
        muDiag_le W _ (fun i => mul_pos (Real.sqrt_pos.mpr (hω _)) (hd i))
    _ < g⁻¹ := by linarith

end ConnectomeGain
