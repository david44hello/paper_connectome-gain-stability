-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.SpectralTools
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

open Matrix

namespace ConnectomeGain

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity of a path of resolvents applied to the all-ones vector. If a
component first vanished, the equation would force every component to be at least one. -/
theorem positive_resolvent [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (s : ℝ) (hs : 0 ≤ s) (hdet : ∀ t ∈ Set.Icc 0 s, (1 - t • A).det ≠ 0) :
    ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ ∀ i, y i - s * (A *ᵥ y) i = 1 := by
  let B := fun t : ℝ => 1 - t • A
  let y := fun t => (B t)⁻¹ *ᵥ (fun _ => (1 : ℝ))
  have hy (t) (ht : t ∈ Set.Icc 0 s) (i : ι) : y t i - t * (A *ᵥ y t) i = 1 := by
    have eq : B t *ᵥ y t = fun _ => (1 : ℝ) := by
      unfold y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)),
        Matrix.one_mulVec]
    unfold B at eq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at eq
    exact congrFun eq i
  have cy (i : ι) : ContinuousOn (fun t => y t i) (Set.Icc 0 s) := by
    have cB : Continuous B :=
      continuous_matrix fun i j => by simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    intro t ht
    have ci : ContinuousAt (fun t => (B t)⁻¹) t :=
      (continuousAt_matrix_inv (B t) (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hdet t ht))).comp cB.continuousAt
    have cv : Continuous (fun U : Matrix ι ι ℝ => (U *ᵥ fun _ => (1 : ℝ)) i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const
    exact (cv.continuousAt.comp ci).continuousWithinAt
  let m := fun t => Finset.univ.inf' Finset.univ_nonempty (y t)
  have cm : ContinuousOn m (Set.Icc 0 s) :=
    ContinuousOn.finset_inf'_apply (f := fun i t => y t i) _ (fun i _ => cy i)
  have hm (t) (ht : t ∈ Set.Icc 0 s) : m t ≠ 0 := by
    intro hz
    have hn (j) : 0 ≤ y t j := hz ▸ (show m t ≤ y t j from
      Finset.inf'_le _ (Finset.mem_univ j))
    have hp : 0 < m t := by
      apply (Finset.lt_inf'_iff _).mpr
      intro i _
      have hAy : 0 ≤ (A *ᵥ y t) i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hn j)
      linarith [hy t ht i, mul_nonneg ht.1 hAy]
    exact hp.ne' hz
  have h0 : 0 < m 0 := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    linarith [hy 0 ⟨le_rfl, hs⟩ i]
  have hp := isPreconnected_Icc.lt_of_ne cm hm ⟨0, ⟨le_rfl, hs⟩, h0⟩
    (show s ∈ Set.Icc 0 s from ⟨hs, le_rfl⟩)
  exact ⟨y s, fun i => lt_of_lt_of_le hp (Finset.inf'_le _ (Finset.mem_univ i)),
    hy s ⟨hs, le_rfl⟩⟩

/-- The largest eigenvalue modulus is strictly below any positive number
whose reciprocal lies in the initial nonsingular interval. -/
theorem rad_lt_of_segment [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (r : ℝ) (hr : 0 < r) (hd : ∀ t ∈ Set.Icc 0 r⁻¹, (1 - t • A).det ≠ 0) :
    specRad A < r := by
  obtain ⟨z, hz, hnorm⟩ := realizes (cplx A) (fun z => ‖z‖)
  change ‖z‖ = specRad A at hnorm
  obtain ⟨v, hv, he⟩ := mem_vec.mp hz
  obtain ⟨y, hy, heq⟩ := positive_resolvent A hA r⁻¹ (by positivity) hd
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖ / y i)
    Finset.univ_nonempty
  let c := ‖v i‖ / y i
  have bound (j : ι) : ‖v j‖ ≤ c * y j := (div_le_iff₀ (hy j)).mp (hmax j (Finset.mem_univ j))
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hc : 0 < c := pos_of_mul_pos_left ((norm_pos_iff.mpr hj).trans_le (bound j)) (hy j).le
  have hi : c * y i = ‖v i‖ := div_mul_cancel₀ _ (hy i).ne'
  have hlt : (A *ᵥ y) i < r * y i := by
    have h := heq i
    field_simp at h
    linarith
  have hest : ‖z‖ * ‖v i‖ < r * ‖v i‖ := calc
    ‖z‖ * ‖v i‖ = ‖(cplx A *ᵥ v) i‖ := by rw [he, Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ∑ j, ‖(cplx A) i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, c * (A i j * y j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, cplx, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hA i j), mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (bound j) (hA i j)
    _ = c * (A *ᵥ y) i := by rw [← Finset.mul_sum]; rfl
    _ < c * (r * y i) := mul_lt_mul_of_pos_left hlt hc
    _ = r * ‖v i‖ := by rw [mul_left_comm, hi]
  rw [← hnorm]
  exact lt_of_mul_lt_mul_right hest (norm_nonneg _)

theorem initial_segment (A : Matrix ι ι ℝ) {r : ℝ} (_hr : 0 < r)
    (h : ∀ x : ℝ, (x : ℂ) ∈ spectrum ℂ (cplx A) → x < r)
    (t : ℝ) (ht : t ∈ Set.Icc 0 r⁻¹) : (1 - t • A).det ≠ 0 := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · simp [← ht0]
  intro he
  have hr' : r ≤ t⁻¹ := by
    simpa using one_div_le_one_div_of_le ht0 ht.2
  exact (h _ (real_mem.mpr ((inv_mem ht0.ne').mpr he))).not_ge hr'

/-- Weak Perron theorem, including reducible and nilpotent matrices. -/
theorem perron [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    (specRad A : ℂ) ∈ spectrum ℂ (cplx A) := by
  obtain ⟨z, hz, hnorm⟩ := realizes (cplx A) (fun z => ‖z‖)
  change ‖z‖ = specRad A at hnorm
  rcases (norm_nonneg z).eq_or_lt with h0 | hp
  · rwa [← hnorm, ← h0, Complex.ofReal_zero, ← norm_eq_zero.mp h0.symm]
  have hr : 0 < specRad A := hnorm ▸ hp
  by_contra hn
  have hull (x : ℝ) (hx : (x : ℂ) ∈ spectrum ℂ (cplx A)) : x < specRad A := by
    have hle : x ≤ specRad A := by
      simpa only [Complex.ofReal_re] using (Complex.re_le_norm _).trans (norm_le hx)
    exact hle.lt_of_ne fun e => hn (e ▸ hx)
  exact (rad_lt_of_segment A hA _ hr (initial_segment A hr hull)).false

end Spectral

end ConnectomeGain

