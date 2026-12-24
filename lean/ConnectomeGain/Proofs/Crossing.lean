-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import ConnectomeGain.Proofs.SpectralTools
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module

/-!
# Eigenvalue crossings of `T⁻¹(-I + gW)`

* Static singularities: `det(T⁻¹(-I + gW)) = (∏ τ_i⁻¹) det(-I + gW)`, and `det(-I + gW) = 0` iff
  `1/g` is a real eigenvalue of `W`.
* An explicit `2 × 2` example in which heterogeneous time constants produce a pure imaginary
  eigenvalue pair of `T⁻¹(-I + gW)` below the threshold `g = 1/α_max(W)`.
* For a uniform time constant `τ`, the affine spectral mapping
  `z ∈ σ(τ⁻¹(-I + cW)) ↔ (τz + 1)/c ∈ σ(W)` (with algebraic multiplicities), and the resulting
  classification of the first crossing.
-/

@[expose] public section

open Matrix Polynomial

namespace ConnectomeGain

namespace Crossing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Affine spectral mapping -/

theorem scalar_sub_affine (A : Matrix ι ι ℂ) (τ c z : ℂ) (hτ : τ ≠ 0) (hc : c ≠ 0) :
    scalar ι z - τ⁻¹ • (-1 + c • A) = (c / τ) • (scalar ι ((τ * z + 1) / c) - A) := by
  have h1 : c / τ * ((τ * z + 1) / c) = z + τ⁻¹ := by field_simp
  have h2 : c / τ = τ⁻¹ * c := by ring
  rw [scalar_apply, scalar_apply, ← smul_one_eq_diagonal, ← smul_one_eq_diagonal, smul_sub,
    smul_smul, h1, h2]
  module

theorem charpoly_affine (A : Matrix ι ι ℂ) (τ c : ℂ) (hτ : τ ≠ 0) (hc : c ≠ 0) :
    (τ⁻¹ • (-1 + c • A)).charpoly =
      C ((c / τ) ^ Fintype.card ι) * A.charpoly.comp (C (τ / c) * X + C (1 / c)) := by
  apply Polynomial.funext
  intro z
  have hw : eval z (C (τ / c) * X + C (1 / c)) = (τ * z + 1) / c := by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    field_simp
  rw [eval_charpoly, scalar_sub_affine A τ c z hτ hc, det_smul, eval_mul, eval_C, eval_comp, hw,
    eval_charpoly]

theorem mult_affine (A : Matrix ι ι ℂ) (τ c z : ℂ) (hτ : τ ≠ 0) (hc : c ≠ 0) :
    rootMultiplicity z (τ⁻¹ • (-1 + c • A)).charpoly =
      rootMultiplicity ((τ * z + 1) / c) A.charpoly := by
  have hne : C ((c / τ) ^ Fintype.card ι) * A.charpoly.comp (C (τ / c) * X + C (1 / c)) ≠ 0 := by
    rw [← charpoly_affine A τ c hτ hc]
    exact (charpoly_monic _).ne_zero
  rw [charpoly_affine A τ c hτ hc, rootMultiplicity_mul hne, rootMultiplicity_C, zero_add,
    rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.mpr (div_ne_zero hτ hc))]
  congr 1
  field_simp

theorem mem_affine (A : Matrix ι ι ℂ) (τ c z : ℂ) (hτ : τ ≠ 0) (hc : c ≠ 0) :
    z ∈ spectrum ℂ (τ⁻¹ • (-1 + c • A)) ↔ (τ * z + 1) / c ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    ← rootMultiplicity_pos (charpoly_monic _).ne_zero,
    ← rootMultiplicity_pos (charpoly_monic _).ne_zero, mult_affine A τ c z hτ hc]

omit [Fintype ι] in
theorem cplx_affine (W : Matrix ι ι ℝ) (τ c : ℝ) :
    cplx (τ⁻¹ • (-1 + c • W)) = (τ : ℂ)⁻¹ • (-1 + (c : ℂ) • cplx W) := by
  rw [Spectral.cplx_smul, Spectral.cplx_add, Spectral.cplx_neg_one, Spectral.cplx_smul,
    Complex.ofReal_inv]

theorem mem_real (W : Matrix ι ι ℝ) (τ c : ℝ) (hτ : τ ≠ 0) (hc : c ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + c • W))) ↔
      ((τ : ℂ) * z + 1) / (c : ℂ) ∈ spectrum ℂ (cplx W) := by
  rw [cplx_affine]
  exact mem_affine _ _ _ z (Complex.ofReal_ne_zero.mpr hτ) (Complex.ofReal_ne_zero.mpr hc)

theorem mult_real (W : Matrix ι ι ℝ) (τ c : ℝ) (hτ : τ ≠ 0) (hc : c ≠ 0) (z : ℂ) :
    rootMultiplicity z (cplx (τ⁻¹ • (-1 + c • W))).charpoly =
      rootMultiplicity (((τ : ℂ) * z + 1) / (c : ℂ)) (cplx W).charpoly := by
  rw [cplx_affine]
  exact mult_affine _ _ _ z (Complex.ofReal_ne_zero.mpr hτ) (Complex.ofReal_ne_zero.mpr hc)

theorem re_pre (τ c : ℝ) (z : ℂ) : (((τ : ℂ) * z + 1) / (c : ℂ)).re = (τ * z.re + 1) / c := by
  rw [Complex.div_ofReal_re]
  simp

/-- Below the threshold `g α_max(W) < 1` the matrix `τ⁻¹(-I + gW)` is Hurwitz. -/
theorem hurwitz_below (W : Matrix ι ι ℝ) (τ g : ℝ) (hτ : 0 < τ) (hg : 0 < g)
    (h : g * specAbs W < 1) : IsHurwitz (τ⁻¹ • (-1 + g • W)) := by
  intro z hz
  rw [mem_real W τ g hτ.ne' hg.ne'] at hz
  have h1 := Spectral.re_le hz
  rw [re_pre, div_le_iff₀ hg] at h1
  have h2 : τ * z.re < 0 := by linarith
  by_contra h3
  nlinarith [mul_nonneg hτ.le (not_lt.mp h3)]

/-! ## The critical gain `g = 1/α` -/

theorem pre_crit (τ α : ℝ) (z : ℂ) :
    ((τ : ℂ) * z + 1) / ((α⁻¹ : ℝ) : ℂ) = ((τ : ℂ) * z + 1) * α := by
  rw [Complex.ofReal_inv, div_inv_eq_mul]

theorem mem_crit (W : Matrix ι ι ℝ) (τ α : ℝ) (hτ : τ ≠ 0) (hα : α ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ (cplx (τ⁻¹ • (-1 + α⁻¹ • W))) ↔
      ((τ : ℂ) * z + 1) * α ∈ spectrum ℂ (cplx W) := by
  rw [mem_real W τ α⁻¹ hτ (inv_ne_zero hα), pre_crit]

theorem mult_crit (W : Matrix ι ι ℝ) (τ α : ℝ) (hτ : τ ≠ 0) (hα : α ≠ 0) (z : ℂ) :
    rootMultiplicity z (cplx (τ⁻¹ • (-1 + α⁻¹ • W))).charpoly =
      rootMultiplicity (((τ : ℂ) * z + 1) * α) (cplx W).charpoly := by
  rw [mult_real W τ α⁻¹ hτ (inv_ne_zero hα), pre_crit]

theorem re_neg_crit (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) (z : ℂ)
    (h : (((τ : ℂ) * z + 1) * α).re < α) : z.re < 0 := by
  have e : (((τ : ℂ) * z + 1) * α).re = (τ * z.re + 1) * α := by simp
  rw [e] at h
  have h2 : τ * z.re < 0 := by nlinarith
  by_contra h3
  nlinarith [mul_nonneg hτ.le (not_lt.mp h3)]

theorem pre_crit_inj (τ α : ℝ) (hτ : τ ≠ 0) (hα : α ≠ 0) {z w : ℂ}
    (h : ((τ : ℂ) * z + 1) * α = ((τ : ℂ) * w + 1) * α) : z = w := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have e : (τ : ℂ) * α * (z - w) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with e | e
  · exact absurd e (mul_ne_zero hτ' hα')
  · exact sub_eq_zero.mp e

/-! ## Conjugate eigenvalues of a real matrix -/

theorem mult_conj (W : Matrix ι ι ℝ) (z : ℂ) :
    rootMultiplicity (starRingEnd ℂ z) (cplx W).charpoly =
      rootMultiplicity z (cplx W).charpoly := by
  have hP : (cplx W).charpoly = W.charpoly.map Complex.ofRealHom := by
    rw [← charpoly_map]
    rfl
  have hfix : ((cplx W).charpoly).map (starRingEnd ℂ) = (cplx W).charpoly := by
    rw [hP, Polynomial.map_map]
    congr 1
    ext x
    simp
  conv_rhs => rw [eq_rootMultiplicity_map (f := starRingEnd ℂ) (RingHom.injective _) z, hfix]

theorem mem_of_mult_one {A : Matrix ι ι ℂ} {z : ℂ} (h : rootMultiplicity z A.charpoly = 1) :
    z ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_isRoot_charpoly, ← rootMultiplicity_pos (charpoly_monic _).ne_zero, h]
  exact Nat.one_pos

end Crossing

open Crossing

/-! ## Static singularities -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedVariables false in
theorem thm2_3a_static_proof (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) :
    (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W)).det = (∏ i, (τ i)⁻¹) * (-1 + g • W).det ∧
      ((-1 + g • W).det = 0 ↔ g⁻¹ ∈ spectrum ℝ W) := by
  refine ⟨by rw [det_mul, det_diagonal], ?_⟩
  rw [Spectral.inv_mem hg.ne', show (-1 + g • W) = -(1 - g • W) by abel, det_neg]
  simp

/-! ## A heterogeneous-time-constant example -/

theorem Crossing.spec_example : spectrum ℂ (cplx !![(4 : ℝ), -3; 3, -2]) = {1} := by
  have hc : cplx !![(4 : ℝ), -3; 3, -2] = !![(4 : ℂ), -3; 3, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cplx]
  ext z
  rw [Set.mem_singleton_iff, hc, Spectral.mem_det]
  have e : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![4, -3; 3, -2]).det = (z - 1) ^ 2 := by
    simp [Matrix.det_fin_two]
    ring
  rw [e, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

theorem Crossing.specAbs_example : specAbs !![(4 : ℝ), -3; 3, -2] = 1 := by
  rw [specAbs, Crossing.spec_example, Set.image_singleton, Complex.one_re, csSup_singleton]

theorem thm2_3a_heterogeneous_example_proof :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → ℝ) (g ω : ℝ), (∀ i, 0 < τ i) ∧
      0 < specAbs W ∧ 0 < g ∧ g < 1 / specAbs W ∧ ω ≠ 0 ∧
      Complex.I * ω ∈ spectrum ℂ (cplx (diagonal (fun i => (τ i)⁻¹) * (-1 + g • W))) := by
  refine ⟨!![4, -3; 3, -2], ![1, 4], 5 / 14, 9 / 28, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [Crossing.specAbs_example]
    norm_num
  · norm_num
  · rw [Crossing.specAbs_example]
    norm_num
  · norm_num
  · have hM : cplx (diagonal (fun i => (![(1 : ℝ), 4] i)⁻¹) *
        (-1 + (5 / 14 : ℝ) • !![(4 : ℝ), -3; 3, -2])) =
        !![(3 / 7 : ℂ), -15 / 14; 15 / 56, -3 / 7] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cplx, Matrix.mul_apply, diagonal_apply] <;> norm_num
    rw [hM, Spectral.mem_det]
    simp [Matrix.det_fin_two]
    linear_combination (81 / 784 : ℂ) * Complex.I_sq

/-! ## Uniform time constant: classification of the first crossing -/

theorem thm2_3b_classes_proof (W : Matrix ι ι ℝ) (τ : ℝ) (hτ : 0 < τ) :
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
        z ≠ -(ω / (τ * specAbs W) : ℝ) * Complex.I → z.re < 0) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0
  -- stability strictly below the critical gain
  have below : 0 < specAbs W → ∀ g : ℝ, 0 < g → g < (specAbs W)⁻¹ →
      IsHurwitz (τ⁻¹ • (-1 + g • W)) := by
    intro hα g hg hgα
    refine hurwitz_below W τ g hτ hg ?_
    calc g * specAbs W < (specAbs W)⁻¹ * specAbs W := mul_lt_mul_of_pos_right hgα hα
      _ = 1 := inv_mul_cancel₀ hα.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hα g hg
    exact hurwitz_below W τ g hτ hg (by nlinarith)
  · intro hα hmem hmult hothers
    have hα0 : specAbs W ≠ 0 := hα.ne'
    have h0 : ((τ : ℂ) * 0 + 1) * (specAbs W : ℂ) = specAbs W := by ring
    refine ⟨below hα, ?_, ?_, ?_⟩
    · rw [mem_crit W τ _ hτ0 hα0, h0]
      exact hmem
    · rw [mult_crit W τ _ hτ0 hα0, h0]
      exact hmult
    · intro z hz hz0
      rw [mem_crit W τ _ hτ0 hα0] at hz
      refine re_neg_crit τ _ hτ hα z (hothers _ hz fun h => hz0 ?_)
      exact pre_crit_inj τ _ hτ0 hα0 (h.trans h0.symm)
  · intro ω hω hα hmem hmult hothers
    have hα0 : specAbs W ≠ 0 := hα.ne'
    have hαC : (specAbs W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
    have hp : ((τ : ℂ) * ((ω / (τ * specAbs W) : ℝ) * Complex.I) + 1) * (specAbs W : ℂ) =
        (specAbs W : ℂ) + ω * Complex.I := by
      push_cast
      field_simp
      ring
    have hm : ((τ : ℂ) * (-(ω / (τ * specAbs W) : ℝ) * Complex.I) + 1) * (specAbs W : ℂ) =
        (specAbs W : ℂ) - ω * Complex.I := by
      push_cast
      field_simp
      ring
    have hconj : starRingEnd ℂ ((specAbs W : ℂ) + ω * Complex.I) =
        (specAbs W : ℂ) - ω * Complex.I := by
      simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    have hmult' : rootMultiplicity ((specAbs W : ℂ) - ω * Complex.I) (cplx W).charpoly = 1 := by
      rw [← hconj, mult_conj]
      exact hmult
    refine ⟨below hα, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_crit W τ _ hτ0 hα0, hp]
      exact hmem
    · rw [mem_crit W τ _ hτ0 hα0, hm]
      exact mem_of_mult_one hmult'
    · rw [mult_crit W τ _ hτ0 hα0, hp]
      exact hmult
    · rw [mult_crit W τ _ hτ0 hα0, hm]
      exact hmult'
    · intro z hz hzp hzm
      rw [mem_crit W τ _ hτ0 hα0] at hz
      refine re_neg_crit τ _ hτ hα z (hothers _ hz (fun h => hzp ?_) (fun h => hzm ?_))
      · exact pre_crit_inj τ _ hτ0 hα0 (h.trans hp.symm)
      · exact pre_crit_inj τ _ hτ0 hα0 (h.trans hm.symm)

end ConnectomeGain
