-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Matrix Set Topology
open scoped NNReal

namespace ConnectomeGain

namespace Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For a globally Lipschitz field there is one step length `h > 0` that works for every start
point: from each `y` a solution runs on `[0, h]`. -/
theorem exists_step {K : ℝ≥0} {f : E → E} (hf : LipschitzWith K f) :
    ∃ h : ℝ, 0 < h ∧ ∀ y : E, ∃ γ : ℝ → E, γ 0 = y ∧
      ∀ t ∈ Icc 0 h, HasDerivWithinAt γ (f (γ t)) (Icc 0 h) t := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hpos : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
  refine ⟨1 / (2 * (K + 1)), hpos, fun y => ?_⟩
  have hy : 0 ≤ ‖f y‖ := norm_nonneg _
  have hpl : IsPicardLindelof (fun _ => f)
      (⟨0, left_mem_Icc.2 hpos.le⟩ : Icc 0 (1 / (2 * (K + 1) : ℝ))) y (‖f y‖₊ + 1) 0 (‖f y‖₊ + K * (‖f y‖₊ + 1)) K := by
    refine IsPicardLindelof.of_time_independent (fun x hx => ?_) hf.lipschitzOnWith ?_
    · have h1 : ‖f x - f y‖ ≤ K * dist x y := by simpa [dist_eq_norm] using hf.dist_le_mul x y
      have h2 : dist x y ≤ ‖f y‖ + 1 := by simpa using hx
      have h3 : ‖f x‖ ≤ ‖f y‖ + ‖f x - f y‖ := norm_le_norm_add_norm_sub' _ _
      have h4 := mul_le_mul_of_nonneg_left h2 hK
      push_cast [coe_nnnorm]
      linarith
    · have hm : max (1 / (2 * (K + 1) : ℝ) - 0) (0 - 0) = 1 / (2 * (K + 1)) := by
        rw [sub_zero, sub_zero, max_eq_left hpos.le]
      push_cast [coe_nnnorm]
      rw [hm, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hK hy]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A globally Lipschitz field has a solution on `[0, ∞)` from every start point: put the
solutions on `[n h, (n + 1) h]` one after the other. -/
theorem exists_forward {K : ℝ≥0} {f : E → E} (hf : LipschitzWith K f) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici t) t := by
  obtain ⟨h, hh, hstep⟩ := exists_step hf
  choose γ hγ0 hγ using hstep
  let y : ℕ → E := fun n => Nat.rec x₀ (fun _ z => γ z h) n
  let x : ℝ → E := fun t => γ (y ⌊t / h⌋₊) (t - ⌊t / h⌋₊ * h)
  -- on the closed interval number `n`, `x` is the piece number `n`, also at the right end
  have key (n : ℕ) : ∀ t ∈ Icc (n * h) ((n + 1) * h), x t = γ (y n) (t - n * h) := by
    intro t ht
    have h0 : 0 ≤ t / h := div_nonneg ((by positivity : (0 : ℝ) ≤ n * h).trans ht.1) hh.le
    rcases ht.2.eq_or_lt with e | l
    · have hfl : ⌊t / h⌋₊ = n + 1 := by
        rw [e, mul_div_cancel_right₀ _ hh.ne']
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      have h1 : t - ((n + 1 : ℕ) : ℝ) * h = 0 := by rw [e]; push_cast; ring
      have h2 : t - n * h = h := by rw [e]; ring
      change γ (y ⌊t / h⌋₊) (t - ⌊t / h⌋₊ * h) = _
      rw [hfl, h1, h2, hγ0]
    · have hfl : ⌊t / h⌋₊ = n :=
        (Nat.floor_eq_iff h0).2 ⟨(le_div_iff₀ hh).2 ht.1, (div_lt_iff₀ hh).2 l⟩
      change γ (y ⌊t / h⌋₊) (t - ⌊t / h⌋₊ * h) = _
      rw [hfl]
  have der (n : ℕ) (t : ℝ) (ht : t ∈ Icc (n * h) ((n + 1) * h)) :
      HasDerivWithinAt x (f (x t)) (Icc (n * h) ((n + 1) * h)) t := by
    have maps : MapsTo (fun s : ℝ => s - n * h) (Icc (n * h) ((n + 1) * h)) (Icc 0 h) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd := (hγ (y n) (t - n * h) (maps ht)).scomp t
      ((hasDerivAt_id t).sub_const (n * h)).hasDerivWithinAt maps
    rw [one_smul, ← key n t ht] at hd
    exact hd.congr (key n) (key n t ht)
  have right (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt x (f (x t)) (Ici t) t := by
    have h1 : (⌊t / h⌋₊ : ℝ) * h ≤ t := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht hh.le))
    have h2 : t < (⌊t / h⌋₊ + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
    exact (der _ t ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩)
  refine ⟨x, ?_, fun t ht => ?_, right⟩
  · have h0 := key 0 0 (by simp [hh.le])
    exact (by simpa [hγ0] using h0 : x 0 = y 0)
  · rcases (mem_Ici.1 ht).eq_or_lt with rfl | pos
    · exact (right 0 le_rfl).continuousWithinAt
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (div_pos pos hh)).ne'
      obtain ⟨h1, h2⟩ := (Nat.ceil_eq_iff n.succ_ne_zero).1 hn
      have h3 : n * h < t := (lt_div_iff₀ hh).1 (by simpa using h1)
      have h4 : t ≤ (n + 1) * h := (div_le_iff₀ hh).1 (by simpa using h2)
      have left : ContinuousWithinAt x (Iic t) t :=
        (der n t ⟨h3.le, h4⟩).continuousWithinAt.mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨h3, h4⟩)
      exact (continuousAt_iff_continuous_left_right.2
        ⟨left, (right t ht).continuousWithinAt⟩).continuousWithinAt

variable {ι : Type*} [Fintype ι]

/-- The activation map `x ↦ φ(x)` is `g`-Lipschitz in the sup norm. -/
theorem lipschitz_applyAct {g : ℝ} (hg : 0 < g) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) :
    LipschitzWith g.toNNReal (applyAct φ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.coe_toNNReal g hg.le]
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b i) hg.le)
  by_cases hab : a i = b i
  · simp [applyAct, hab]
  · obtain ⟨h0, h1⟩ := hφ i (a i) (b i) hab
    have hpos : 0 < |a i - b i| := abs_pos.2 (sub_ne_zero.2 hab)
    rw [← abs_of_nonneg h0, abs_div, div_le_iff₀ hpos] at h1
    simpa [applyAct, Real.dist_eq] using h1

/-- The right-hand side of system (1) is globally Lipschitz. -/
theorem lipschitz_field (W : Matrix ι ι ℝ) {g : ℝ} (hg : 0 < g) (τ : ι → ℝ)
    {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (I : ι → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (field τ W φ I) := by
  let P : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi fun i => (τ i)⁻¹ • LinearMap.proj i)
  let M : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap W.mulVecLin
  exact ⟨_, P.lipschitzWith.comp ((LipschitzWith.id.neg.add
    (M.lipschitzWith.comp (lipschitz_applyAct hg hφ))).add (LipschitzWith.const I))⟩

end Existence

/-- System (1) with a constant drive has a solution on `[0, ∞)` from every start point. -/
theorem exists_solution {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) {g : ℝ}
    (hg : 0 < g) (τ : ι → ℝ) {φ : ι → ℝ → ℝ} (hφ : SlopeBounded g φ) (I x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsSolution τ W φ (fun _ => I) x := by
  obtain ⟨K, hK⟩ := Existence.lipschitz_field W hg τ hφ I
  exact Existence.exists_forward hK x₀

end ConnectomeGain
