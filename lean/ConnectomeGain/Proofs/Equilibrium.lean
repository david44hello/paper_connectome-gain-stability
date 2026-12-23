-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Equilibria of firing-rate networks: existence, uniqueness, stability, input-to-state bounds

For `x' = T⁻¹(-x + W φ(x) + I)` with slope-bounded activations (`0 ≤ φ_i' ≤ g`):

* if some positive diagonal `D` has `g λ_max((D W D⁻¹ + (D W D⁻¹)ᵀ)/2) < 1`, the equilibrium
  exists, is unique, and is globally exponentially stable (a Persidskii-type Lyapunov function);
* if `g ‖D W D⁻¹‖₂ < 1`, two solutions driven by different time-varying inputs satisfy an
  asymptotic input-to-state bound in the weighted norm `‖D (x - y)‖₂`.

Existence is proved without Brouwer's theorem: after the change of variables
`t = x + c φ(x)` the equilibrium equation becomes a strongly monotone Lipschitz equation in the
weighted inner product `⟨a, b⟩_D = Σ d_i² a_i b_i`, solved by Banach's fixed point theorem.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Matrix Filter Topology Set

namespace ConnectomeGain

namespace Equilibrium

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Weighted inner product -/

/-- The weighted inner product `Σ d_i² a_i b_i`. -/
noncomputable def pin (d a b : ι → ℝ) : ℝ := ∑ i, d i ^ 2 * a i * b i

theorem pin_term_nonneg (d a : ι → ℝ) (i : ι) : 0 ≤ d i ^ 2 * a i * a i := by
  rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

theorem pin_self_nonneg (d a : ι → ℝ) : 0 ≤ pin d a a :=
  Finset.sum_nonneg fun i _ => pin_term_nonneg d a i

theorem pin_cross (d a b : ι → ℝ) : 2 * pin d a b ≤ pin d a a + pin d b b := by
  simp only [pin, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [mul_nonneg (sq_nonneg (d i)) (sq_nonneg (a i - b i))]

theorem eq_zero_of_pin_nonpos {d : ι → ℝ} (hd : ∀ i, 0 < d i) {u : ι → ℝ}
    (h : pin d u u ≤ 0) : u = 0 := by
  have h0 : pin d u u = 0 := le_antisymm h (pin_self_nonneg d u)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => pin_term_nonneg d u i).mp h0
  funext i
  have hi := hterm i (Finset.mem_univ i)
  have hd2 : d i ^ 2 ≠ 0 := pow_ne_zero 2 (hd i).ne'
  rw [mul_assoc] at hi
  rcases mul_eq_zero.mp hi with h1 | h1
  · exact absurd h1 hd2
  · exact mul_self_eq_zero.mp h1

theorem dot_self_nonneg {m : Type*} [Fintype m] (x : m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem abs_le_one_of_unit {m : Type*} [Fintype m] {y : m → ℝ} (hy : y ⬝ᵥ y = 1) (i : m) :
    |y i| ≤ 1 := by
  have h1 : y i * y i ≤ y ⬝ᵥ y :=
    Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j))
      (Finset.mem_univ i)
  rw [hy] at h1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### Rayleigh quotient and spectral norm bounds -/

theorem rayleigh_bdd (H : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨∑ i, ∑ j, |H i j|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' := abs_le_one_of_unit (show y ⬝ᵥ y = 1 from hy)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc y i * (H i j * y j) ≤ |y i * (H i j * y j)| := le_abs_self _
    _ = |y i| * (|H i j| * |y j|) := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (|H i j| * 1) := by
        gcongr
        · exact hy' i
        · exact hy' j
    _ = |H i j| := by ring

theorem quad_le_rayleigh (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H * (x ⬝ᵥ x) := by
  by_cases hx : x ⬝ᵥ x = 0
  · have : x = 0 := dotProduct_self_eq_zero.mp hx
    subst this; simp
  · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm hx)
    set n := Real.sqrt (x ⬝ᵥ x) with hn
    have hnpos : 0 < n := Real.sqrt_pos.mpr hpos
    have hn2 : n * n = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
    have hy : (n⁻¹ • x) ⬝ᵥ (n⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hn2]
      field_simp
    have hle : (n⁻¹ • x) ⬝ᵥ (H *ᵥ (n⁻¹ • x)) ≤ rayleighMax H :=
      le_csSup (rayleigh_bdd H) ⟨_, hy, rfl⟩
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle
    have he : x ⬝ᵥ (H *ᵥ x) = n * n * (n⁻¹ * (n⁻¹ * x ⬝ᵥ (H *ᵥ x))) := by
      field_simp
    rw [he, ← hn2]
    calc n * n * (n⁻¹ * (n⁻¹ * x ⬝ᵥ (H *ᵥ x))) ≤ n * n * rayleighMax H :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = rayleighMax H * (n * n) := by ring

theorem symPart_quad (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (symPart M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  unfold symPart
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, mulVec_transpose,
    dotProduct_comm v (v ᵥ* M), ← dotProduct_mulVec, smul_eq_mul]
  ring

theorem scaled_quad {d : ι → ℝ} (hd : ∀ i, 0 < d i) (W : Matrix ι ι ℝ) (u : ι → ℝ) :
    (fun i => d i * u i) ⬝ᵥ (scaled d W *ᵥ fun i => d i * u i) = pin d u (W *ᵥ u) := by
  simp only [dotProduct, mulVec, scaled, scaledRect, pin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := (hd j).ne'
  field_simp

/-- The quadratic-form bound `⟨u, W u⟩_D ≤ μ̂_D(W) ⟨u, u⟩_D`. -/
theorem pin_W_le {d : ι → ℝ} (hd : ∀ i, 0 < d i) (W : Matrix ι ι ℝ) (u : ι → ℝ) :
    pin d u (W *ᵥ u) ≤ muHat d W * pin d u u := by
  have h := quad_le_rayleigh (symPart (scaled d W)) (fun i => d i * u i)
  rw [symPart_quad, scaled_quad hd] at h
  have he : (fun i => d i * u i) ⬝ᵥ (fun i => d i * u i) = pin d u u := by
    simp only [dotProduct, pin]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he] at h
  exact h

/-- A crude bound for `‖D W D⁻¹‖₂²` (sum of squared entries). -/
noncomputable def kW (d : ι → ℝ) (W : Matrix ι ι ℝ) : ℝ := ∑ i, d i ^ 2 * ∑ j, (W i j / d j) ^ 2

theorem kW_nonneg (d : ι → ℝ) (W : Matrix ι ι ℝ) : 0 ≤ kW d W :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pin_Wv_le {d : ι → ℝ} (hd : ∀ i, 0 < d i) (W : Matrix ι ι ℝ) (b : ι → ℝ) :
    pin d (W *ᵥ b) (W *ᵥ b) ≤ kW d W * pin d b b := by
  unfold pin kW
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => W i j / d j)
    (fun j => d j * b j)
  have he : ∑ j, W i j / d j * (d j * b j) = (W *ᵥ b) i := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by field_simp [(hd j).ne']
  have he2 : ∑ j, (d j * b j) ^ 2 = ∑ j, d j ^ 2 * b j * b j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [he, he2] at hcs
  calc d i ^ 2 * (W *ᵥ b) i * (W *ᵥ b) i = d i ^ 2 * ((W *ᵥ b) i ^ 2) := by ring
    _ ≤ d i ^ 2 * ((∑ j, (W i j / d j) ^ 2) * ∑ j, d j ^ 2 * b j * b j) := by gcongr
    _ = _ := by ring

theorem nrm2_nonneg {m : Type*} [Fintype m] (x : m → ℝ) : 0 ≤ nrm2 x := Real.sqrt_nonneg _

theorem nrm2_sq {m : Type*} [Fintype m] (x : m → ℝ) : nrm2 x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dot_self_nonneg x)

theorem nrm2_smul {m : Type*} [Fintype m] {c : ℝ} (hc : 0 ≤ c) (x : m → ℝ) :
    nrm2 (c • x) = c * nrm2 x := by
  unfold nrm2
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]

theorem dot_le_nrm2 {m : Type*} [Fintype m] (a b : m → ℝ) : a ⬝ᵥ b ≤ nrm2 a * nrm2 b := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  simpa [nrm2, dotProduct, sq] using this

theorem opNorm2_bdd {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    BddAbove ((fun x : n → ℝ => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine ⟨Real.sqrt (∑ i, (∑ j, |A i j|) ^ 2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' := abs_le_one_of_unit (show y ⬝ᵥ y = 1 from hy)
  unfold nrm2
  apply Real.sqrt_le_sqrt
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : |(A *ᵥ y) i| ≤ ∑ j, |A i j| := by
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy' j)
  calc (A *ᵥ y) i * (A *ᵥ y) i = |(A *ᵥ y) i| ^ 2 := by rw [sq_abs, sq]
    _ ≤ (∑ j, |A i j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem opNorm2_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ opNorm2 A :=
  Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact nrm2_nonneg _)

theorem mulVec_nrm2_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    nrm2 (A *ᵥ x) ≤ opNorm2 A * nrm2 x := by
  by_cases hx : x ⬝ᵥ x = 0
  · have : x = 0 := dotProduct_self_eq_zero.mp hx
    subst this
    simp [nrm2]
  · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm hx)
    have hn : 0 < nrm2 x := Real.sqrt_pos.mpr hpos
    have hn2 : nrm2 x * nrm2 x = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
    have hy : ((nrm2 x)⁻¹ • x) ⬝ᵥ ((nrm2 x)⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hn2]
      field_simp
    have hle : nrm2 (A *ᵥ ((nrm2 x)⁻¹ • x)) ≤ opNorm2 A :=
      le_csSup (opNorm2_bdd A) ⟨_, hy, rfl⟩
    rw [mulVec_smul, nrm2_smul (inv_nonneg.mpr hn.le), inv_mul_le_iff₀ hn] at hle
    linarith [mul_comm (nrm2 x) (opNorm2 A)]

/-- `⟨z, W u⟩_D ≤ ν̂_D(W) g ‖Dz‖²` when `|u_i| ≤ g |z_i|`. -/
theorem pin_W_le_nu {d : ι → ℝ} (hd : ∀ i, 0 < d i) (W : Matrix ι ι ℝ) {g : ℝ} (hg : 0 ≤ g)
    (z u : ι → ℝ) (hu : ∀ i, |u i| ≤ g * |z i|) :
    pin d z (W *ᵥ u) ≤ nuHat d W * g * pin d z z := by
  set Dz : ι → ℝ := fun i => d i * z i with hDz
  set Du : ι → ℝ := fun i => d i * u i with hDu
  have h1 : pin d z (W *ᵥ u) = Dz ⬝ᵥ (scaled d W *ᵥ Du) := by
    simp only [Dz, Du, dotProduct, mulVec, scaled, scaledRect, pin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := (hd j).ne'
    field_simp
  have hzz : nrm2 Dz ^ 2 = pin d z z := by
    rw [nrm2_sq]
    simp only [Dz, dotProduct, pin]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDuz : nrm2 Du ≤ g * nrm2 Dz := by
    unfold nrm2
    calc Real.sqrt (Du ⬝ᵥ Du) ≤ Real.sqrt (g ^ 2 * (Dz ⬝ᵥ Dz)) := by
          apply Real.sqrt_le_sqrt
          simp only [Du, Dz, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have := pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
          rw [mul_pow, sq_abs, sq_abs] at this
          nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (d i))]
      _ = g * Real.sqrt (Dz ⬝ᵥ Dz) := by
          rw [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg]
  have hν : 0 ≤ nuHat d W := opNorm2_nonneg _
  rw [h1]
  calc Dz ⬝ᵥ (scaled d W *ᵥ Du) ≤ nrm2 Dz * nrm2 (scaled d W *ᵥ Du) := dot_le_nrm2 _ _
    _ ≤ nrm2 Dz * (nuHat d W * nrm2 Du) :=
        mul_le_mul_of_nonneg_left (mulVec_nrm2_le _ _) (nrm2_nonneg _)
    _ ≤ nrm2 Dz * (nuHat d W * (g * nrm2 Dz)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDuz hν) (nrm2_nonneg _)
    _ = nuHat d W * g * nrm2 Dz ^ 2 := by ring
    _ = _ := by rw [hzz]

/-! ### Slope-bounded activations -/

theorem slope_rep {g : ℝ} (hg : 0 ≤ g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (i : ι)
    (a b : ℝ) : ∃ s, 0 ≤ s ∧ s ≤ g ∧ φ i a - φ i b = s * (a - b) := by
  by_cases h : a = b
  · exact ⟨0, le_rfl, hg, by simp [h]⟩
  · refine ⟨(φ i a - φ i b) / (a - b), (hφ i a b h).1, (hφ i a b h).2, ?_⟩
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem slope_sq {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (i : ι)
    (a b : ℝ) : (φ i a - φ i b) ^ 2 ≤ g * ((φ i a - φ i b) * (a - b)) := by
  obtain ⟨s, hs0, hsg, he⟩ := slope_rep hg.le hφ i a b
  rw [he]
  nlinarith [mul_nonneg (sub_nonneg.2 hsg) (mul_nonneg hs0 (sq_nonneg (a - b)))]

theorem slope_prod_nonneg {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ)
    (i : ι) (a b : ℝ) : 0 ≤ (φ i a - φ i b) * (a - b) := by
  obtain ⟨s, hs0, _, he⟩ := slope_rep hg.le hφ i a b
  rw [he]
  nlinarith [mul_nonneg hs0 (sq_nonneg (a - b))]

theorem slope_abs {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (i : ι)
    (a b : ℝ) : |φ i a - φ i b| ≤ g * |a - b| := by
  obtain ⟨s, hs0, hsg, he⟩ := slope_rep hg.le hφ i a b
  rw [he, abs_mul, abs_of_nonneg hs0]
  exact mul_le_mul_of_nonneg_right hsg (abs_nonneg _)

theorem act_continuous {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (i : ι) :
    Continuous (φ i) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨g, hg.le⟩) fun a b => by
    rw [Real.dist_eq, Real.dist_eq]; exact slope_abs hg hφ i a b).continuous

/-- `⟨u, u⟩_D ≤ g ⟨u, x - y⟩_D` for `u = φ(x) - φ(y)`. -/
theorem pin_slope {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (d : ι → ℝ)
    (x y : ι → ℝ) :
    pin d (applyAct φ x - applyAct φ y) (applyAct φ x - applyAct φ y) ≤
      g * pin d (applyAct φ x - applyAct φ y) (x - y) := by
  unfold pin
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (slope_sq hg hφ i (x i) (y i)) (sq_nonneg (d i))
  simp only [Pi.sub_apply, applyAct]
  nlinarith [h]

/-! ### Uniqueness -/

theorem equilibrium_unique {W : Matrix ι ι ℝ} {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ}
    (hφ : SlopeBounded g φ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (hμ : g * muHat d W < 1)
    {I x y : ι → ℝ} (hx : IsEquilibrium W φ I x) (hy : IsEquilibrium W φ I y) : x = y := by
  unfold IsEquilibrium at hx hy
  set u := applyAct φ x - applyAct φ y with hu
  have hz : x - y = W *ᵥ u := by
    calc x - y = (W *ᵥ applyAct φ x + I) - (W *ᵥ applyAct φ y + I) := by rw [← hx, ← hy]
      _ = W *ᵥ u := by rw [hu, mulVec_sub]; abel
  have h1 := pin_slope hg hφ d x y
  rw [← hu, hz] at h1
  have h2 := pin_W_le hd W u
  have hB := pin_self_nonneg d u
  have h3 : pin d u u ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h2 hg.le]
  have hu0 : u = 0 := eq_zero_of_pin_nonpos hd h3
  have : x - y = 0 := by rw [hz, hu0, mulVec_zero]
  exact sub_eq_zero.mp this

/-! ### Existence -/

/-- Banach's fixed point theorem in the weighted Euclidean norm `‖v‖_D² = Σ d_i² v_i²`. -/
theorem exists_fixed_of_pin_contraction {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (S : (ι → ℝ) → ι → ℝ) {q : ℝ} (hq : q < 1)
    (hS : ∀ t s, pin d (S t - S s) (S t - S s) ≤ q * pin d (t - s) (t - s)) :
    ∃ t, S t = t := by
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun v => WithLp.toLp 2 (fun i => d i * S (fun j => v j / d j) i)
  have hdist : ∀ v w : EuclideanSpace ℝ ι,
      dist v w = Real.sqrt (pin d (fun j => v j / d j - w j / d j)
        (fun j => v j / d j - w j / d j)) := by
    intro v w
    rw [EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, sq_abs]
    have := (hd i).ne'
    field_simp
  have hdistF : ∀ v w : EuclideanSpace ℝ ι,
      dist (F v) (F w) = Real.sqrt (pin d (S (fun j => v j / d j) - S (fun j => w j / d j))
        (S (fun j => v j / d j) - S (fun j => w j / d j))) := by
    intro v w
    rw [EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, Real.dist_eq, sq_abs, Pi.sub_apply]
    ring
  let k : NNReal := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
  have hk : k < 1 := by
    rw [← NNReal.coe_lt_coe]
    show Real.sqrt q < 1
    rw [Real.sqrt_lt' one_pos]
    simpa using hq
  have hF : ContractingWith k F := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [hdistF, hdist]
    show _ ≤ Real.sqrt q * _
    rw [← Real.sqrt_mul' _ (pin_self_nonneg _ _)]
    exact Real.sqrt_le_sqrt (hS _ _)
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := F) hF
  set v := ContractingWith.fixedPoint F hF
  refine ⟨fun j => v j / d j, funext fun i => ?_⟩
  have hi := congrArg (fun w : EuclideanSpace ℝ ι => w i) hfix
  simp only [F] at hi
  have := (hd i).ne'
  field_simp
  linarith [hi]

/-- The scalar map `a ↦ a + c φ_i(a)` is onto. -/
theorem shift_surj {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) {c : ℝ}
    (hc : 0 < c) (i : ι) : Function.Surjective (fun a => a + c * φ i a) := by
  have hcont : Continuous (fun a => a + c * φ i a) :=
    continuous_id.add (continuous_const.mul (act_continuous hg hφ i))
  refine hcont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (c * φ i 0)
      tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with a ha
    obtain ⟨s, hs0, _, he⟩ := slope_rep hg.le hφ i a 0
    show a + c * φ i 0 ≤ a + c * φ i a
    nlinarith [mul_nonneg hc.le (mul_nonneg hs0 ha.le)]
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (c * φ i 0)
      tendsto_id)
    filter_upwards [eventually_lt_atBot 0] with a ha
    obtain ⟨s, hs0, _, he⟩ := slope_rep hg.le hφ i a 0
    show a + c * φ i a ≤ a + c * φ i 0
    nlinarith [mul_nonneg hc.le (mul_nonneg hs0 (neg_nonneg.mpr ha.le))]

/-- The core strong-monotonicity and Lipschitz estimates in the variable `t = x + c φ(x)`. -/
theorem mono_core {W : Matrix ι ι ℝ} {g : ℝ} (hg : 0 < g) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {c : ℝ} (hcpos : 0 < c) (hc : c * (1 / g - muHat d W) = kW d W + 1)
    (dp dq : ι → ℝ) (h1 : ∀ i, dq i ^ 2 ≤ g * (dq i * dp i)) (h2 : ∀ i, 0 ≤ dq i * dp i) :
    1 / (4 + 4 * c ^ 2) * pin d (fun i => dp i + c * dq i) (fun i => dp i + c * dq i) ≤
        pin d (fun i => dp i + c * dq i) (dp - W *ᵥ dq) ∧
      pin d (dp - W *ᵥ dq) (dp - W *ᵥ dq) ≤
        (2 + 2 * kW d W / c ^ 2) *
          pin d (fun i => dp i + c * dq i) (fun i => dp i + c * dq i) := by
  set dt : ι → ℝ := fun i => dp i + c * dq i with hdt
  set K := kW d W
  set μ := muHat d W
  have hK : 0 ≤ K := kW_nonneg d W
  set A := pin d dp dp
  set B := pin d dq dq
  set X := pin d dp (W *ᵥ dq)
  set Y := pin d dq dp
  set Z := pin d dq (W *ᵥ dq)
  set R := pin d (W *ᵥ dq) (W *ᵥ dq)
  set T2 := pin d dt dt
  have hA0 : 0 ≤ A := pin_self_nonneg d dp
  have hB0 : 0 ≤ B := pin_self_nonneg d dq
  have hG : pin d dt (dp - W *ᵥ dq) = A - X + c * Y - c * Z := by
    simp only [A, X, Y, Z, pin, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hdt, Pi.sub_apply]; ring
  have hX : 2 * X ≤ A + R := pin_cross d dp (W *ᵥ dq)
  have hR : R ≤ K * B := pin_Wv_le hd W dq
  have hZ : Z ≤ μ * B := pin_W_le hd W dq
  have hY : B ≤ g * Y := by
    simp only [B, Y, pin, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith [mul_le_mul_of_nonneg_left (h1 i) (sq_nonneg (d i))]
  have hT : T2 ≤ 2 * A + 2 * c ^ 2 * B := by
    simp only [T2, A, B, pin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [hdt]
      nlinarith [mul_nonneg (sq_nonneg (d i)) (sq_nonneg (dp i - c * dq i))]
  have hTA : A ≤ T2 := by
    simp only [T2, A, pin]
    exact Finset.sum_le_sum fun i _ => by
      simp only [hdt]
      nlinarith [mul_nonneg (sq_nonneg (d i)) (mul_nonneg hcpos.le (h2 i)),
        mul_nonneg (sq_nonneg (d i)) (sq_nonneg (c * dq i))]
  have hTB : c ^ 2 * B ≤ T2 := by
    simp only [T2, B, pin, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simp only [hdt]
      nlinarith [mul_nonneg (sq_nonneg (d i)) (mul_nonneg hcpos.le (h2 i)),
        mul_nonneg (sq_nonneg (d i)) (sq_nonneg (dp i))]
  have hN : pin d (dp - W *ᵥ dq) (dp - W *ᵥ dq) ≤ 2 * A + 2 * R := by
    simp only [A, R, pin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Pi.sub_apply]
      nlinarith [mul_nonneg (sq_nonneg (d i)) (sq_nonneg (dp i + (W *ᵥ dq) i))]
  have hcY : c / g * B ≤ c * Y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hY hcpos.le]
  have hcZ : c * Z ≤ c * μ * B := by nlinarith [mul_le_mul_of_nonneg_left hZ hcpos.le]
  have hc' : c / g * B - c * μ * B = (K + 1) * B := by
    rw [← hc]; ring
  have hGlow : A / 2 + (K / 2 + 1) * B ≤ pin d dt (dp - W *ᵥ dq) := by
    rw [hG]; nlinarith [mul_nonneg hK hB0]
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hGlow (by positivity : (0 : ℝ) ≤ 4 + 4 * c ^ 2),
      mul_nonneg (sq_nonneg c) hA0, mul_nonneg hK hB0, mul_nonneg (mul_nonneg hK hB0)
        (sq_nonneg c)]
  · have hBT : B ≤ T2 / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc pin d (dp - W *ᵥ dq) (dp - W *ᵥ dq) ≤ 2 * A + 2 * (K * B) := by linarith
      _ ≤ 2 * T2 + 2 * (K * (T2 / c ^ 2)) := by
          gcongr
      _ = (2 + 2 * K / c ^ 2) * T2 := by ring

theorem pin_sub_smul (d a b : ι → ℝ) (θ : ℝ) :
    pin d (a - θ • b) (a - θ • b) = pin d a a - 2 * θ * pin d a b + θ ^ 2 * pin d b b := by
  simp only [pin, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem equilibrium_exists {W : Matrix ι ι ℝ} {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ}
    (hφ : SlopeBounded g φ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (hμ : g * muHat d W < 1)
    (I : ι → ℝ) : ∃ x, IsEquilibrium W φ I x := by
  set K := kW d W
  set μ := muHat d W
  have hK : 0 ≤ K := kW_nonneg d W
  have hη : 0 < 1 / g - μ := by
    rw [sub_pos, lt_div_iff₀ hg]; linarith
  set c := (K + 1) / (1 / g - μ) with hcdef
  have hcpos : 0 < c := div_pos (by linarith) hη
  have hc : c * (1 / g - μ) = K + 1 := by rw [hcdef]; field_simp
  choose J hJ using fun i t => shift_surj hg hφ hcpos i t
  -- `p t = J(t)`, `q t = φ(J(t))`, and `t = p t + c q t` coordinatewise
  let p : (ι → ℝ) → ι → ℝ := fun t i => J i (t i)
  let Φ : (ι → ℝ) → ι → ℝ := fun t => p t - W *ᵥ applyAct φ (p t)
  set m := 1 / (4 + 4 * c ^ 2) with hm
  set L := 2 + 2 * K / c ^ 2 with hL
  have hmpos : 0 < m := by positivity
  have hLpos : 0 < L := by positivity
  set θ := m / L with hθ
  have hθpos : 0 < θ := div_pos hmpos hLpos
  let S : (ι → ℝ) → ι → ℝ := fun t => t - θ • (Φ t - I)
  have hS : ∀ t s, pin d (S t - S s) (S t - S s) ≤ (1 - m ^ 2 / L) * pin d (t - s) (t - s) := by
    intro t s
    set dp := p t - p s
    set dq := applyAct φ (p t) - applyAct φ (p s)
    have hts : t - s = fun i => dp i + c * dq i := by
      funext i
      have ht := hJ i (t i)
      have hs := hJ i (s i)
      simp only at ht hs
      simp only [Pi.sub_apply, dp, dq, p, applyAct]
      linarith
    have hΦ : Φ t - Φ s = dp - W *ᵥ dq := by
      simp only [Φ, dp, dq, mulVec_sub]; abel
    have hdiff : S t - S s = (t - s) - θ • (Φ t - Φ s) := by
      simp only [S, smul_sub]; abel
    have h1 : ∀ i, dq i ^ 2 ≤ g * (dq i * dp i) := fun i => by
      simpa [dq, dp, applyAct] using slope_sq hg hφ i (p t i) (p s i)
    have h2 : ∀ i, 0 ≤ dq i * dp i := fun i => by
      simpa [dq, dp, applyAct] using slope_prod_nonneg hg hφ i (p t i) (p s i)
    obtain ⟨hGm, hNL⟩ := mono_core (W := W) hg hd hcpos hc dp dq h1 h2
    rw [hdiff, pin_sub_smul, hΦ, hts]
    rw [← hm, ← hL] at *
    set T2 := pin d (fun i => dp i + c * dq i) (fun i => dp i + c * dq i)
    set G := pin d (fun i => dp i + c * dq i) (dp - W *ᵥ dq)
    set N2 := pin d (dp - W *ᵥ dq) (dp - W *ᵥ dq)
    have hT0 : 0 ≤ T2 := pin_self_nonneg _ _
    calc T2 - 2 * θ * G + θ ^ 2 * N2 ≤ T2 - 2 * θ * (m * T2) + θ ^ 2 * (L * T2) := by
          nlinarith [mul_le_mul_of_nonneg_left hGm (by positivity : (0 : ℝ) ≤ 2 * θ),
            mul_le_mul_of_nonneg_left hNL (by positivity : (0 : ℝ) ≤ θ ^ 2)]
      _ = (1 - m ^ 2 / L) * T2 := by rw [hθ]; field_simp; ring
  have hq : 1 - m ^ 2 / L < 1 := by
    have : 0 < m ^ 2 / L := by positivity
    linarith
  obtain ⟨t, ht⟩ := exists_fixed_of_pin_contraction hd S hq hS
  refine ⟨p t, ?_⟩
  have hΦI : Φ t = I := by
    have h0 : θ • (Φ t - I) = 0 := by
      have := congrArg (fun v => t - v) ht
      simp only [S, sub_sub_cancel, sub_self] at this
      exact this
    have := (smul_eq_zero.mp h0).resolve_left hθpos.ne'
    exact sub_eq_zero.mp this
  unfold IsEquilibrium
  have := hΦI
  simp only [Φ] at this
  rw [← this]
  abel


/-- A positive diagonal scaling realizing `g μ̂_D(W) < 1` when `g μ_{2,diag}(W) < 1`. -/
theorem exists_good_scaling {W : Matrix ι ι ℝ} {g : ℝ} (hg : 0 < g) (hμ : g * muDiag W < 1) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * muHat d W < 1 := by
  have h1 : muDiag W < 1 / g := by rw [lt_div_iff₀ hg]; linarith
  have hne : ((fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}).Nonempty :=
    ⟨_, ⟨fun _ => 1, fun _ => one_pos, rfl⟩⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h1
  refine ⟨d, hd, ?_⟩
  rw [lt_div_iff₀ hg] at hlt
  linarith

/-! ### Comparison principle for right derivatives -/

theorem gronwall_right {V V' : ℝ → ℝ} {a K e : ℝ} (hc : ContinuousOn V (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hb : ∀ t, a ≤ t → V' t ≤ K * V t + e) {t : ℝ} (ht : a ≤ t) :
    V t ≤ gronwallBound (V a) K e (t - a) :=
  le_gronwallBound_of_liminf_deriv_right_le (hc.mono Icc_subset_Ici_self)
    (fun x hx _ hr => (hd x hx.1).liminf_right_slope_le hr) le_rfl
    (fun x hx => hb x hx.1) t ⟨ht, le_rfl⟩

/-! ### Global exponential stability (Persidskii-type Lyapunov function) -/

/-- `0 ≤ ∫₀^s ψ ≤ g s²/2` for a continuous `ψ` with `ψ(r)` between `0` and `g r`. -/
theorem prim_bounds {ψ : ℝ → ℝ} (hψ : Continuous ψ) {g : ℝ}
    (hpos : ∀ r, 0 ≤ r → 0 ≤ ψ r ∧ ψ r ≤ g * r) (hneg : ∀ r, r ≤ 0 → g * r ≤ ψ r ∧ ψ r ≤ 0)
    (s : ℝ) : 0 ≤ (∫ r in (0 : ℝ)..s, ψ r) ∧ (∫ r in (0 : ℝ)..s, ψ r) ≤ g / 2 * s ^ 2 := by
  have hlin : Continuous fun r : ℝ => g * r := continuous_const.mul continuous_id
  rcases le_total 0 s with hs | hs
  · have hgi : ∫ r in (0 : ℝ)..s, g * r = g / 2 * s ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    refine ⟨?_, ?_⟩
    · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs (continuous_const.intervalIntegrable 0 s)
        (hψ.intervalIntegrable 0 s) (fun r hr => (hpos r hr.1).1)
      simpa using this
    · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs (hψ.intervalIntegrable 0 s)
        (hlin.intervalIntegrable 0 s) (fun r hr => (hpos r hr.1).2)
      rwa [hgi] at this
  · have hgi : ∫ r in s..(0 : ℝ), g * r = -(g / 2 * s ^ 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [intervalIntegral.integral_symm s 0]
    refine ⟨?_, ?_⟩
    · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs (hψ.intervalIntegrable s 0)
        (continuous_const.intervalIntegrable s 0) (fun r hr => (hneg r hr.2).2)
      simp only [intervalIntegral.integral_zero] at this
      linarith
    · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs (hlin.intervalIntegrable s 0)
        (hψ.intervalIntegrable s 0) (fun r hr => (hneg r hr.2).1)
      rw [hgi] at this
      linarith

theorem stability [Nonempty ι] {W : Matrix ι ι ℝ} {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ}
    (hφ : SlopeBounded g φ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (hμ : g * muHat d W < 1)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {I xs : ι → ℝ} (hxs : IsEquilibrium W φ I xs) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → ι → ℝ, IsSolution τ W φ (fun _ => I) x →
      ∀ t : ℝ, 0 ≤ t → nrm2 (x t - xs) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - xs) := by
  set K := kW d W
  set μ := muHat d W
  have hK : 0 ≤ K := kW_nonneg d W
  set η := 1 / g - μ with hηdef
  have hη : 0 < η := by rw [hηdef, sub_pos, lt_div_iff₀ hg]; linarith
  have hgη : g * η = 1 - g * μ := by rw [hηdef]; field_simp
  set ε := η / (1 + K) with hεdef
  have hε : 0 < ε := div_pos hη (by linarith)
  have hεK : ε * K ≤ η := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨i1, -, hi1⟩ := Finset.exists_min_image Finset.univ (fun i => τ i * d i ^ 2)
    Finset.univ_nonempty
  obtain ⟨i2, -, hi2⟩ := Finset.exists_max_image Finset.univ (fun i => τ i * d i ^ 2)
    Finset.univ_nonempty
  obtain ⟨i3, -, hi3⟩ := Finset.exists_max_image Finset.univ τ Finset.univ_nonempty
  set wmin := τ i1 * d i1 ^ 2
  set wmax := τ i2 * d i2 ^ 2
  set τM := τ i3
  have hwmin : 0 < wmin := mul_pos (hτ i1) (pow_pos (hd i1) 2)
  have hwmax : 0 < wmax := mul_pos (hτ i2) (pow_pos (hd i2) 2)
  have hτM : 0 < τM := hτ i3
  set cc := ε / ((ε + g) * τM) with hccdef
  have hcc : 0 < cc := by positivity
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ι → ℝ → ℝ, ψ = fun i s => φ i (xs i + s) - φ i (xs i) := ⟨_, rfl⟩
  have hψ_apply : ∀ i s, ψ i s = φ i (xs i + s) - φ i (xs i) := fun i s => by rw [hψdef]
  have hψc : ∀ i, Continuous (ψ i) := fun i => by
    rw [hψdef]
    exact ((act_continuous hg hφ i).comp (continuous_const.add continuous_id)).sub
      continuous_const
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ι → ℝ → ℝ, Ψ = fun i s => ∫ r in (0 : ℝ)..s, ψ i r := ⟨_, rfl⟩
  have hΨd : ∀ i s, HasDerivAt (Ψ i) (ψ i s) s := fun i s => by
    rw [hΨdef]
    exact ((hψc i).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΨc : ∀ i, Continuous (Ψ i) := fun i =>
    continuous_iff_continuousAt.2 fun s => (hΨd i s).continuousAt
  have hΨb : ∀ i s, 0 ≤ Ψ i s ∧ Ψ i s ≤ g / 2 * s ^ 2 := by
    intro i s
    rw [hΨdef]
    refine prim_bounds (hψc i) (fun r hr => ?_) (fun r hr => ?_) s
    · obtain ⟨σ, hσ0, hσg, he⟩ := slope_rep hg.le hφ i (xs i + r) (xs i)
      have : ψ i r = σ * r := by rw [hψ_apply, he]; ring
      rw [this]
      constructor <;> nlinarith
    · obtain ⟨σ, hσ0, hσg, he⟩ := slope_rep hg.le hφ i (xs i + r) (xs i)
      have : ψ i r = σ * r := by rw [hψ_apply, he]; ring
      rw [this]
      constructor <;> nlinarith
  refine ⟨Real.sqrt ((ε + g) * wmax / (ε * wmin)), cc / 2, Real.sqrt_pos.mpr (by positivity),
    by positivity, ?_⟩
  intro x hx t ht
  have hxc : ∀ i, ContinuousOn (fun r => x r i) (Ici 0) := fun i =>
    (continuous_apply i).comp_continuousOn hx.1
  let V : ℝ → ℝ := fun s =>
    ∑ i, τ i * d i ^ 2 * (ε / 2 * (x s i - xs i) ^ 2 + Ψ i (x s i - xs i))
  let V' : ℝ → ℝ := fun s => ∑ i, τ i * d i ^ 2 *
      ((ε * (x s i - xs i) + ψ i (x s i - xs i)) * field τ W φ I (x s) i)
  have hVc : ContinuousOn V (Ici 0) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((continuousOn_const.mul (((hxc i).sub continuousOn_const).pow 2)).add
      ((hΨc i).comp_continuousOn ((hxc i).sub continuousOn_const)))
  have hVd : ∀ s, 0 ≤ s → HasDerivWithinAt V (V' s) (Ici s) s := by
    intro s hs
    have hxd := hasDerivWithinAt_pi.mp (hx.2 s hs)
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    have hzi : HasDerivWithinAt (fun r => x r i - xs i) (field τ W φ I (x s) i) (Ici s) s :=
      (hxd i).sub_const (xs i)
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * (x s i - xs i)) (x s i - xs i) := by
      simpa using hasDerivAt_pow 2 (x s i - xs i)
    have hf : HasDerivAt (fun r => ε / 2 * r ^ 2 + Ψ i r)
        (ε * (x s i - xs i) + ψ i (x s i - xs i)) (x s i - xs i) :=
      ((h2.const_mul (ε / 2)).add (hΨd i _)).congr_deriv (by ring)
    exact (hf.comp_hasDerivWithinAt s hzi).const_mul (τ i * d i ^ 2)
  have hVup : ∀ s, V s ≤ (ε + g) / 2 * τM * pin d (x s - xs) (x s - xs) := by
    intro s
    simp only [V, pin, Finset.mul_sum, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := (hΨb i (x s i - xs i)).2
    have hτi : τ i ≤ τM := hi3 i (Finset.mem_univ i)
    have hw : 0 ≤ τ i * d i ^ 2 := mul_nonneg (hτ i).le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hb hw, mul_le_mul_of_nonneg_right hτi
      (by positivity : 0 ≤ (ε + g) / 2 * d i ^ 2 * (x s i - xs i) ^ 2)]
  have hVlow : ∀ s, ε / 2 * wmin * ((x s - xs) ⬝ᵥ (x s - xs)) ≤ V s := by
    intro s
    simp only [V, dotProduct, Finset.mul_sum, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := (hΨb i (x s i - xs i)).1
    have hwi : wmin ≤ τ i * d i ^ 2 := hi1 i (Finset.mem_univ i)
    nlinarith [mul_le_mul_of_nonneg_right hwi
      (by positivity : 0 ≤ ε / 2 * (x s i - xs i) ^ 2),
      mul_nonneg (mul_nonneg (hτ i).le (sq_nonneg (d i))) hb]
  have hVup0 : V 0 ≤ (ε + g) / 2 * wmax * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) := by
    simp only [V, dotProduct, Finset.mul_sum, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := (hΨb i (x 0 i - xs i)).2
    have hwi : τ i * d i ^ 2 ≤ wmax := hi2 i (Finset.mem_univ i)
    have hw : 0 ≤ τ i * d i ^ 2 := mul_nonneg (hτ i).le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hb hw, mul_le_mul_of_nonneg_right hwi
      (by positivity : 0 ≤ (ε + g) / 2 * (x 0 i - xs i) ^ 2)]
  have hbound : ∀ s, 0 ≤ s → V' s ≤ -cc * V s + 0 := by
    intro s _
    set u := applyAct φ (x s) - applyAct φ xs with hu
    have hI : ∀ i, I i = xs i - (W *ᵥ applyAct φ xs) i := fun i => by
      have := congrFun hxs i
      simp only [Pi.add_apply] at this
      linarith
    have hWu : ∀ i, (W *ᵥ u) i = (W *ᵥ applyAct φ (x s)) i - (W *ᵥ applyAct φ xs) i :=
      fun i => by simp only [hu, mulVec_sub, Pi.sub_apply]
    have hψu : ∀ i, ψ i (x s i - xs i) = u i := fun i => by
      rw [hψ_apply, show xs i + (x s i - xs i) = x s i by ring]
      simp only [hu, Pi.sub_apply, applyAct]
    have hterm : ∀ i, τ i * d i ^ 2 *
        ((ε * (x s i - xs i) + ψ i (x s i - xs i)) * field τ W φ I (x s) i) =
        -ε * (d i ^ 2 * (x s i - xs i) * (x s i - xs i)) +
          ε * (d i ^ 2 * (x s i - xs i) * (W *ᵥ u) i) - d i ^ 2 * u i * (x s i - xs i) +
          d i ^ 2 * u i * (W *ᵥ u) i := by
      intro i
      have hτi := (hτ i).ne'
      rw [hψu i, hWu i]
      simp only [field]
      rw [hI i]
      have hu' : u i = φ i (x s i) - φ i (xs i) := by simp only [hu, Pi.sub_apply, applyAct]
      field_simp
      ring
    have hV' : V' s = -ε * pin d (x s - xs) (x s - xs) + ε * pin d (x s - xs) (W *ᵥ u) -
        pin d u (x s - xs) + pin d u (W *ᵥ u) := by
      simp only [V', hterm, pin, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
    set A := pin d (x s - xs) (x s - xs)
    set B := pin d u u
    set X := pin d (x s - xs) (W *ᵥ u)
    set Y := pin d u (x s - xs)
    set Z := pin d u (W *ᵥ u)
    have hA0 : 0 ≤ A := pin_self_nonneg _ _
    have hB0 : 0 ≤ B := pin_self_nonneg _ _
    have hX : 2 * X ≤ A + K * B := by
      have := pin_cross d (x s - xs) (W *ᵥ u)
      have := pin_Wv_le hd W u
      linarith
    have hY : B ≤ g * Y := pin_slope hg hφ d (x s) xs
    have hZ : Z ≤ μ * B := pin_W_le hd W u
    have hgεK : g * (ε * K) ≤ 1 - g * μ := by
      rw [← hgη]; exact mul_le_mul_of_nonneg_left hεK hg.le
    have hgμ : g * μ < 1 := hμ
    have h2 : g * (Z - Y + ε * K / 2 * B) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hZ hg.le, mul_le_mul_of_nonneg_right hgεK hB0]
    have h3 : Z - Y + ε * K / 2 * B ≤ 0 := by
      by_contra hc
      have hc' : 0 < Z - Y + ε * K / 2 * B := lt_of_not_ge hc
      have := mul_pos hg hc'
      linarith
    have h1 : ε * X ≤ ε / 2 * A + ε * K / 2 * B := by
      nlinarith [mul_le_mul_of_nonneg_left hX hε.le]
    have hV'le : V' s ≤ -(ε / 2) * A := by rw [hV']; linarith
    have hcV : cc * V s ≤ ε / 2 * A := by
      calc cc * V s ≤ cc * ((ε + g) / 2 * τM * A) := mul_le_mul_of_nonneg_left (hVup s) hcc.le
        _ = ε / 2 * A := by rw [hccdef]; field_simp
    linarith
  have hG := gronwall_right (V := V) (V' := V') (a := 0) (K := -cc) (e := 0) hVc hVd hbound ht
  rw [gronwallBound_ε0, sub_zero] at hG
  have hE := Real.exp_pos (-cc * t)
  have hN0 : 0 ≤ (x 0 - xs) ⬝ᵥ (x 0 - xs) := dot_self_nonneg _
  have hNt : (x t - xs) ⬝ᵥ (x t - xs) ≤
      (ε + g) * wmax / (ε * wmin) * Real.exp (-cc * t) * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) := by
    have h3 : ε / 2 * wmin * ((x t - xs) ⬝ᵥ (x t - xs)) ≤
        (ε + g) / 2 * wmax * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) * Real.exp (-cc * t) := by
      calc ε / 2 * wmin * ((x t - xs) ⬝ᵥ (x t - xs)) ≤ V t := hVlow t
        _ ≤ V 0 * Real.exp (-cc * t) := hG
        _ ≤ (ε + g) / 2 * wmax * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) * Real.exp (-cc * t) :=
            mul_le_mul_of_nonneg_right hVup0 hE.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e1 : (x t - xs) ⬝ᵥ (x t - xs) * (ε * wmin) =
        2 * (ε / 2 * wmin * ((x t - xs) ⬝ᵥ (x t - xs))) := by ring
    have e2 : (ε + g) * wmax * Real.exp (-cc * t) * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) =
        2 * ((ε + g) / 2 * wmax * ((x 0 - xs) ⬝ᵥ (x 0 - xs)) * Real.exp (-cc * t)) := by ring
    rw [e1, e2]
    linarith
  have hE2 : Real.exp (-(cc / 2) * t) ^ 2 = Real.exp (-cc * t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq : nrm2 (x t - xs) ^ 2 ≤ (Real.sqrt ((ε + g) * wmax / (ε * wmin)) *
      Real.exp (-(cc / 2) * t) * nrm2 (x 0 - xs)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hE2, nrm2_sq, nrm2_sq]
    exact hNt
  exact (sq_le_sq₀ (nrm2_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.exp_pos _).le) (nrm2_nonneg _))).mp hsq


/-! ### Input-to-state bound under time-varying forcing -/

/-- The core comparison: if `V' ≤ -k V + R/(2δ)` with eventually `R ≤ L'²`, then eventually
`V ≤ L'²/(2 δ k) + η'`. -/
theorem eventually_le_of_comparison {V V' R : ℝ → ℝ} {k δ L' η' : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hη' : 0 < η') (hc : ContinuousOn V (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hb : ∀ t, 0 ≤ t → V' t ≤ -k * V t + R t / (2 * δ))
    (hR : ∀ᶠ t in atTop, R t ≤ L' ^ 2) :
    ∀ᶠ t in atTop, V t ≤ L' ^ 2 / (2 * δ * k) + η' := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hR
  set t₀ := max t₁ 0
  set e := L' ^ 2 / (2 * δ)
  have he0 : 0 ≤ e := by positivity
  have hG : ∀ t, t₀ ≤ t → V t ≤ gronwallBound (V t₀) (-k) e (t - t₀) := by
    intro t ht
    refine gronwall_right (hc.mono (Ici_subset_Ici.mpr (le_max_right _ _)))
      (fun s hs => hd s ((le_max_right _ _).trans hs)) (fun s hs => ?_) ht
    have hRs := ht₁ s ((le_max_left _ _).trans hs)
    have := hb s ((le_max_right _ _).trans hs)
    have : R s / (2 * δ) ≤ e := div_le_div_of_nonneg_right hRs (by positivity)
    linarith
  have h1 : Tendsto (fun t => -k * (t - t₀)) atTop atBot := by
    have := Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hk)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    simpa [sub_eq_add_neg] using this
  have hexp : Tendsto (fun t => V t₀ * Real.exp (-k * (t - t₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (V t₀)
  filter_upwards [hexp.eventually (gt_mem_nhds hη'), eventually_ge_atTop t₀] with t h1 h2
  have hVt := hG t h2
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hk.ne')] at hVt
  have hE := Real.exp_pos (-k * (t - t₀))
  have hek : e / -k * (Real.exp (-k * (t - t₀)) - 1) ≤ e / k := by
    rw [div_neg, neg_mul, ← mul_neg, neg_sub]
    have : 0 ≤ e / k := div_nonneg he0 hk.le
    nlinarith
  have : e / k = L' ^ 2 / (2 * δ * k) := by rw [div_div]
  linarith

theorem input_to_state {P Cn : Type*} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Cn]
    (WPP : Matrix P P ℝ) (WPC : Matrix P Cn ℝ) (g : ℝ) (hg : 0 < g) (φ : P → ℝ → ℝ)
    (hφ : SlopeBounded g φ) (d : P → ℝ) (hd : ∀ i, 0 < d i) (hν : g * nuHat d WPP < 1)
    (τ : P → ℝ) (hτ : ∀ i, 0 < τ i) (IP : ℝ → P → ℝ) (uC vC : ℝ → Cn → ℝ)
    (x y : ℝ → P → ℝ)
    (hx : IsSolution τ WPP φ (fun t => WPC *ᵥ uC t + IP t) x)
    (hy : IsSolution τ WPP φ (fun t => WPC *ᵥ vC t + IP t) y) :
    limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (x t i - y t i)))) atTop ≤
      ENNReal.ofReal (Real.sqrt ((⨆ i, τ i) / (⨅ i, τ i)) / (1 - g * nuHat d WPP)) *
        limsup (fun t => ENNReal.ofReal (nrm2 (fun i => d i * (WPC *ᵥ (uC t - vC t)) i)))
          atTop := by
  set ν := nuHat d WPP with hνdef
  set δ := 1 - g * ν with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set τM := ⨆ i, τ i with hτMdef
  set τm := ⨅ i, τ i with hτmdef
  have hτle : ∀ i, τ i ≤ τM := fun i => le_ciSup (Set.finite_range τ).bddAbove i
  have hτge : ∀ i, τm ≤ τ i := fun i => ciInf_le (Set.finite_range τ).bddBelow i
  have hτm : 0 < τm := by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := τ)
    rw [hτmdef, ← hi]
    exact hτ i
  have hτM : 0 < τM := lt_of_lt_of_le hτm ((hτge (Classical.arbitrary P)).trans (hτle _))
  set K₀ := Real.sqrt (τM / τm) / δ with hK₀def
  have hK₀ : 0 < K₀ := div_pos (Real.sqrt_pos.mpr (div_pos hτM hτm)) hδ
  have hxc : ∀ i, ContinuousOn (fun s => x s i) (Ici 0) := fun i =>
    (continuous_apply i).comp_continuousOn hx.1
  have hyc : ∀ i, ContinuousOn (fun s => y s i) (Ici 0) := fun i =>
    (continuous_apply i).comp_continuousOn hy.1
  let V : ℝ → ℝ := fun s => ∑ i, τ i * d i ^ 2 * ((x s i - y s i) ^ 2 / 2)
  let V' : ℝ → ℝ := fun s => ∑ i, τ i * d i ^ 2 * ((x s i - y s i) *
      (field τ WPP φ (WPC *ᵥ uC s + IP s) (x s) i - field τ WPP φ (WPC *ᵥ vC s + IP s) (y s) i))
  let r : ℝ → ℝ := fun s => nrm2 (fun i => d i * (WPC *ᵥ (uC s - vC s)) i)
  let a : ℝ → ℝ := fun s => nrm2 (fun i => d i * (x s i - y s i))
  have hVc : ContinuousOn V (Ici 0) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((((hxc i).sub (hyc i)).pow 2).div_const 2)
  have hVd : ∀ s, 0 ≤ s → HasDerivWithinAt V (V' s) (Ici s) s := by
    intro s hs
    have hxd := hasDerivWithinAt_pi.mp (hx.2 s hs)
    have hyd := hasDerivWithinAt_pi.mp (hy.2 s hs)
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    have hzi : HasDerivWithinAt (fun r => x r i - y r i)
        (field τ WPP φ (WPC *ᵥ uC s + IP s) (x s) i -
          field τ WPP φ (WPC *ᵥ vC s + IP s) (y s) i) (Ici s) s := (hxd i).sub (hyd i)
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * (x s i - y s i)) (x s i - y s i) := by
      simpa using hasDerivAt_pow 2 (x s i - y s i)
    have hf : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (x s i - y s i) (x s i - y s i) :=
      (h2.div_const 2).congr_deriv (by ring)
    exact (hf.comp_hasDerivWithinAt s hzi).const_mul (τ i * d i ^ 2)
  have hVa : ∀ s, τm * a s ^ 2 ≤ 2 * V s := by
    intro s
    simp only [a, V, nrm2_sq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (hτge i)
      (by positivity : (0 : ℝ) ≤ d i ^ 2 * (x s i - y s i) ^ 2)]
  have hV'b : ∀ s, 0 ≤ s → V' s ≤ -(δ / τM) * V s + r s ^ 2 / (2 * δ) := by
    intro s _
    set u := applyAct φ (x s) - applyAct φ (y s) with hu
    set f := WPC *ᵥ (uC s - vC s) with hf
    have hWu : ∀ i, (WPP *ᵥ u) i =
        (WPP *ᵥ applyAct φ (x s)) i - (WPP *ᵥ applyAct φ (y s)) i :=
      fun i => by simp only [hu, mulVec_sub, Pi.sub_apply]
    have hfi : ∀ i, f i = (WPC *ᵥ uC s) i - (WPC *ᵥ vC s) i :=
      fun i => by simp only [hf, mulVec_sub, Pi.sub_apply]
    have hterm : ∀ i, τ i * d i ^ 2 * ((x s i - y s i) *
        (field τ WPP φ (WPC *ᵥ uC s + IP s) (x s) i -
          field τ WPP φ (WPC *ᵥ vC s + IP s) (y s) i)) =
        -(d i ^ 2 * (x s i - y s i) * (x s i - y s i)) +
          d i ^ 2 * (x s i - y s i) * (WPP *ᵥ u) i + d i ^ 2 * (x s i - y s i) * f i := by
      intro i
      have hτi := (hτ i).ne'
      rw [hWu i, hfi i]
      simp only [field, Pi.add_apply]
      field_simp
      ring
    have hV'eq : V' s = -pin d (x s - y s) (x s - y s) + pin d (x s - y s) (WPP *ᵥ u) +
        pin d (x s - y s) f := by
      simp only [V', hterm, pin, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    set A := pin d (x s - y s) (x s - y s)
    have hA0 : 0 ≤ A := pin_self_nonneg _ _
    have hWb : pin d (x s - y s) (WPP *ᵥ u) ≤ ν * g * A :=
      pin_W_le_nu hd WPP hg.le (x s - y s) u (fun i => by
        simpa [hu, applyAct] using slope_abs hg hφ i (x s i) (y s i))
    have hcross : 2 * δ * pin d (x s - y s) f ≤ δ ^ 2 * A + pin d f f := by
      simp only [A, pin, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (sq_nonneg (d i)) (sq_nonneg (δ * (x s - y s) i - f i))]
    have hR : pin d f f = r s ^ 2 := by
      simp only [r, nrm2_sq, dotProduct, pin, hf]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hVle : V s ≤ τM / 2 * A := by
      simp only [V, A, pin, Finset.mul_sum, Pi.sub_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [mul_le_mul_of_nonneg_right (hτle i)
        (by positivity : (0 : ℝ) ≤ d i ^ 2 * (x s i - y s i) ^ 2)]
    have h1 : pin d (x s - y s) f ≤ δ / 2 * A + pin d f f / (2 * δ) := by
      have h2δ : 0 < 2 * δ := by positivity
      rw [show δ / 2 * A + pin d f f / (2 * δ) = (δ ^ 2 * A + pin d f f) / (2 * δ) by
        field_simp, le_div_iff₀ h2δ]
      linarith
    have h2 : δ / τM * V s ≤ δ / 2 * A := by
      calc δ / τM * V s ≤ δ / τM * (τM / 2 * A) :=
            mul_le_mul_of_nonneg_left hVle (by positivity)
        _ = δ / 2 * A := by field_simp
    have hgν : ν * g * A = (1 - δ) * A := by rw [hδdef]; ring
    rw [hV'eq, ← hR]
    have : -(δ / τM) * V s = -(δ / τM * V s) := by ring
    rw [this]
    nlinarith
  -- the tail estimate for every admissible bound on the forcing
  have htail : ∀ L' : ℝ, 0 < L' → (∀ᶠ t in atTop, r t < L') → ∀ η : ℝ, 0 < η →
      limsup (fun t => ENNReal.ofReal (a t)) atTop ≤ ENNReal.ofReal (K₀ * L' + η) := by
    intro L' hL' hev η hη
    have hk : 0 < δ / τM := div_pos hδ hτM
    have hRsq : ∀ᶠ t in atTop, r t ^ 2 ≤ L' ^ 2 := by
      filter_upwards [hev] with t ht
      exact pow_le_pow_left₀ (nrm2_nonneg _) ht.le 2
    have hη' : 0 < η ^ 2 * τm / 2 := by positivity
    have hev2 := eventually_le_of_comparison (V := V) (V' := V') (R := fun t => r t ^ 2)
      hk hδ hη' hVc hVd hV'b hRsq
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev2] with t ht
    apply ENNReal.ofReal_le_ofReal
    have hK0sq : K₀ ^ 2 = τM / τm / δ ^ 2 := by
      rw [hK₀def, div_pow, Real.sq_sqrt (div_pos hτM hτm).le]
    have hek : L' ^ 2 / (2 * δ * (δ / τM)) = L' ^ 2 * τM / (2 * δ ^ 2) := by
      field_simp
    rw [hek] at ht
    have ha2 : a t ^ 2 ≤ K₀ ^ 2 * L' ^ 2 + η ^ 2 := by
      have h3 : τm * a t ^ 2 ≤ τm * (K₀ ^ 2 * L' ^ 2 + η ^ 2) := by
        calc τm * a t ^ 2 ≤ 2 * V t := hVa t
          _ ≤ 2 * (L' ^ 2 * τM / (2 * δ ^ 2) + η ^ 2 * τm / 2) := by linarith
          _ = τm * (K₀ ^ 2 * L' ^ 2 + η ^ 2) := by rw [hK0sq]; field_simp
      exact le_of_mul_le_mul_left h3 hτm
    have h0 : 0 ≤ K₀ * L' + η := by positivity
    rw [← sq_le_sq₀ (nrm2_nonneg _) h0]
    nlinarith [mul_nonneg (mul_nonneg hK₀.le hL'.le) hη.le]
  -- pass to the limit in the bound on the forcing
  set R := limsup (fun t => ENNReal.ofReal (r t)) atTop with hRdef
  show limsup (fun t => ENNReal.ofReal (a t)) atTop ≤ ENNReal.ofReal K₀ * R
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hεr : (0 : ℝ) < ε := hε
  have hK0' : ENNReal.ofReal K₀ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hK₀
  have hRfin : R ≠ ⊤ := by
    intro hR
    rw [hR, ENNReal.mul_top hK0'] at hfin
    exact lt_irrefl _ hfin
  set R0 := R.toReal
  have hR0 : 0 ≤ R0 := ENNReal.toReal_nonneg
  have hReq : R = ENNReal.ofReal R0 := (ENNReal.ofReal_toReal hRfin).symm
  set L' := R0 + (ε : ℝ) / (2 * K₀) with hL'def
  have hL' : 0 < L' := by positivity
  have hev : ∀ᶠ t in atTop, r t < L' := by
    have hlt : R < ENNReal.ofReal L' := by
      rw [hReq, ENNReal.ofReal_lt_ofReal_iff hL']
      have : 0 < (ε : ℝ) / (2 * K₀) := by positivity
      linarith
    filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht
    exact (ENNReal.ofReal_lt_ofReal_iff hL').mp ht
  calc limsup (fun t => ENNReal.ofReal (a t)) atTop ≤ ENNReal.ofReal (K₀ * L' + (ε : ℝ) / 2) :=
        htail L' hL' hev _ (by positivity)
    _ = ENNReal.ofReal K₀ * R + ε := by
      rw [hReq, ← ENNReal.ofReal_mul hK₀.le, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by positivity) hεr.le]
      congr 1
      rw [hL'def]
      field_simp
      ring

end Equilibrium

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Main results -/

open Equilibrium in
theorem thm1_3_ges_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (hμ : g * muDiag W < 1)
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (φ : ι → ℝ → ℝ) (hφ : SlopeBounded g φ) (I : ι → ℝ) :
    (∃! xs : ι → ℝ, IsEquilibrium W φ I xs) ∧
      ∀ xs : ι → ℝ, IsEquilibrium W φ I xs →
        ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → ι → ℝ, IsSolution τ W φ (fun _ => I) x →
          ∀ t : ℝ, 0 ≤ t → nrm2 (x t - xs) ≤ C * Real.exp (-κ * t) * nrm2 (x 0 - xs) := by
  obtain ⟨d, hd, hdμ⟩ := exists_good_scaling hg hμ
  obtain ⟨xs, hxs⟩ := equilibrium_exists hg hφ hd hdμ I
  exact ⟨⟨xs, hxs, fun y hy => equilibrium_unique hg hφ hd hdμ hy hxs⟩,
    fun xs hxs => stability hg hφ hd hdμ hτ hxs⟩

theorem thm4_2b_dynamic_proof {P Cn : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype Cn]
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
  Equilibrium.input_to_state WPP WPC g hg φ hφ d hd hν τ hτ IP uC vC x y hx hy

end ConnectomeGain
