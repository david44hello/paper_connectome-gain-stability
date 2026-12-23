-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.SpectralTools
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

public section

open Matrix

namespace ConnectomeGain

open Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Gain

/-- Factor the modulated pencil into the unperturbed pencil and a return difference. -/
theorem post_det {K : Type*} [Field K] (X D : Matrix ι ι K) (c : K)
    (hu : (c • (1 : Matrix ι ι K) - X).det ≠ 0) :
    (c • (1 : Matrix ι ι K) - (1 + D) * X).det = 0 ↔
      (1 - D * (X * (c • (1 : Matrix ι ι K) - X)⁻¹)).det = 0 := by
  let B := c • (1 : Matrix ι ι K) - X
  have fac : c • (1 : Matrix ι ι K) - (1 + D) * X = (1 - D * (X * B⁻¹)) * B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc D, Matrix.mul_assoc X,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one]
    unfold B
    noncomm_ring
  rw [fac, Matrix.det_mul, mul_eq_zero]
  exact or_iff_left hu

/-- Rotating the two rectangular factors after restricting to the support
retains the entries of the principal submatrix, even for empty support. -/
theorem reduced_det (M : Matrix ι ι ℝ) (S : Finset ι) (δ : ι → ℝ)
    (hs : ∀ i, i ∉ S → δ i = 0) :
    (1 - diagonal δ * M).det =
      (1 - diagonal (fun i : S => δ i) * subMat M S).det := by
  let E : Matrix ι S ℝ := fun i j => if i = (j : ι) then 1 else 0
  let B : Matrix S ι ℝ := fun i j => δ i * M i j
  have h1 : diagonal δ * M = E * B := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : S)]
      · simp [E, B]
      · intro k _ hne
        have hn : i ≠ (k : ι) := fun e => hne (Subtype.ext e.symm)
        simp [E, hn]
      · simp
    · have hn (k : S) : i ≠ (k : ι) := fun e => hi (e.symm ▸ k.property)
      simp [E, hn, hs i hi]
  have h2 : diagonal (fun i : S => δ i) * subMat M S = B * E := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp [E, B, subMat]
  rw [h1, h2, Matrix.det_one_sub_mul_comm]

theorem shift {K : Type*} [Field K] (X : Matrix ι ι K) (z : K) :
    z ∈ spectrum K (-1 + X) ↔ (1 + z) ∈ spectrum K X := by
  rw [mem_det, mem_det, add_smul, one_smul]
  have he : z • (1 : Matrix ι ι K) - (-1 + X) = 1 + z • (1 : Matrix ι ι K) - X := by
    abel
  rw [he]

theorem static_det (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W)) :
    (1 - g • W).det ≠ 0 := by
  intro he
  have h : (0 : ℝ) ∈ spectrum ℝ (-1 + g • W) := by
    rw [shift, add_zero, mem_det, one_smul]
    exact he
  simpa using hH _ (real_mem.mpr h)

theorem rank_k (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W))
    (S : Finset ι) (δ : ι → ℝ) (hs : ∀ i, i ∉ S → δ i = 0) :
    (-1 + g • ((1 + diagonal δ) * W)).det = 0 ↔
      (1 - diagonal (fun i : S => δ i) * subMat (resolventM0 g W) S).det = 0 := by
  have h := post_det (g • W) (diagonal δ) 1 (by rw [one_smul]; exact static_det W g hH)
  rw [one_smul, Matrix.mul_smul] at h
  rw [← reduced_det _ _ _ hs, resolventM0, ← h]
  rw [show -1 + g • ((1 + diagonal δ) * W) = -(1 - g • ((1 + diagonal δ) * W)) by abel,
    Matrix.det_neg]
  simp

theorem single (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W))
    (i : ι) (δ : ℝ) :
    (-1 + g • ((1 + diagonal (Pi.single i δ)) * W)).det = 0 ↔
      δ * resolventM0 g W i i = 1 := by
  let S : Finset ι := {i}
  let _ : Unique S := {
    default := ⟨i, Finset.mem_singleton_self _⟩
    uniq := fun j => Subtype.ext (Finset.mem_singleton.mp j.property) }
  rw [rank_k W g hH S _ (by
    intro j hj
    exact Pi.single_eq_of_ne (fun e => hj (Finset.mem_singleton.mpr e)) _),
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_mul,
    sub_eq_zero, eq_comm]
  change (Pi.single i δ : ι → ℝ) i * resolventM0 g W i i = 1 ↔ _
  rw [Pi.single_eq_same]

theorem uniform (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W))
    (S : Finset ι) (δ : ℝ) (hδ : 0 < δ) :
    (-1 + g • ((1 + diagonal (fun i => if i ∈ S then δ else 0)) * W)).det = 0 ↔
      δ⁻¹ ∈ spectrum ℝ (subMat (resolventM0 g W) S) := by
  rw [rank_k W g hH S _ (by intro i hi; simp [hi]), Spectral.inv_mem hδ.ne']
  have eq : diagonal (fun i : S => if (i : ι) ∈ S then δ else 0) *
      subMat (resolventM0 g W) S = δ • subMat (resolventM0 g W) S := by
    ext i j
    rw [diagonal_mul, ite_eq_left i.property, Matrix.smul_apply, smul_eq_mul]
  rw [eq]

end Gain

theorem thm3_3b_rank_k_proof (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (hH : IsHurwitz (-1 + g • W)) :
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
        (sSup {μ : ℝ | μ ∈ spectrum ℝ (subMat (resolventM0 g W) S) ∧ 0 < μ})⁻¹) := by
  have _ := hg
  refine ⟨Gain.rank_k W g hH, Gain.single W g hH, Gain.uniform W g hH, ?_⟩
  intro S h
  let M := subMat (resolventM0 g W) S
  let P := {μ : ℝ | μ ∈ spectrum ℝ M ∧ 0 < μ}
  have hf : P.Finite := (Matrix.finite_spectrum M).subset fun _ hx => hx.1
  have hn : P.Nonempty := h
  obtain ⟨he, hp⟩ : sSup P ∈ spectrum ℝ M ∧ 0 < sSup P := hn.csSup_mem hf
  refine ⟨⟨inv_pos.mpr hp, (Gain.uniform W g hH S _ (inv_pos.mpr hp)).mpr ?_⟩, ?_⟩
  · rw [inv_inv]
    exact he
  · intro δ hδ
    have hmem : δ⁻¹ ∈ P := ⟨(Gain.uniform W g hH S δ hδ.1).mp hδ.2, inv_pos.mpr hδ.1⟩
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ.1) (le_csSup hf.bddAbove hmem)

end ConnectomeGain

