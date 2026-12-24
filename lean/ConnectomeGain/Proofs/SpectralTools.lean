-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open Matrix

namespace ConnectomeGain

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_det {K : Type*} [Field K] {A : Matrix ι ι K} {z : K} :
    z ∈ spectrum K A ↔ (z • (1 : Matrix ι ι K) - A).det = 0 := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

theorem mem_vec {K : Type*} [Field K] {A : Matrix ι ι K} {z : K} :
    z ∈ spectrum K A ↔ ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [mem_det, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (a := z • _)]

theorem nonempty [Nonempty ι] (A : Matrix ι ι ℂ) : (spectrum ℂ A).Nonempty := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A.charpoly (by
    rw [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim]
    exact_mod_cast Fintype.card_ne_zero)
  exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

theorem realizes [Nonempty ι] (A : Matrix ι ι ℂ) (f : ℂ → ℝ) :
    ∃ z ∈ spectrum ℂ A, f z = sSup (f '' spectrum ℂ A) :=
  ((nonempty A).image f).csSup_mem ((Matrix.finite_spectrum A).image f)

theorem re_le {A : Matrix ι ι ℝ} {z : ℂ} (hz : z ∈ spectrum ℂ (cplx A)) :
    z.re ≤ specAbs A :=
  le_csSup ((Matrix.finite_spectrum (cplx A)).image Complex.re).bddAbove ⟨z, hz, rfl⟩

theorem norm_le {A : Matrix ι ι ℝ} {z : ℂ} (hz : z ∈ spectrum ℂ (cplx A)) :
    ‖z‖ ≤ specRad A :=
  le_csSup ((Matrix.finite_spectrum (cplx A)).image (fun x => ‖x‖)).bddAbove ⟨z, hz, rfl⟩

omit [DecidableEq ι] in
theorem cplx_mul (A B : Matrix ι ι ℝ) : cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

section
omit [Fintype ι] [DecidableEq ι]

theorem cplx_smul (t : ℝ) (A : Matrix ι ι ℝ) :
    cplx (t • A) = (t : ℂ) • cplx A := by
  ext i j
  simp [cplx]

theorem cplx_add (A B : Matrix ι ι ℝ) : cplx (A + B) = cplx A + cplx B :=
  Matrix.map_add _ Complex.ofReal_add _ _

theorem cplx_sub (A B : Matrix ι ι ℝ) : cplx (A - B) = cplx A - cplx B :=
  Matrix.map_sub _ Complex.ofReal_sub _ _

end

section
omit [Fintype ι]

theorem cplx_one : cplx (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem cplx_neg_one : cplx (-1 : Matrix ι ι ℝ) = -1 := by
  rw [cplx, Matrix.map_neg _ Complex.ofReal_neg, ← cplx, cplx_one]

theorem cplx_diag (d : ι → ℝ) : cplx (diagonal d) = diagC d := by
  ext i j
  simp [cplx, diagC, diagonal_apply, apply_ite (fun x : ℝ => (x : ℂ))]

end

theorem real_mem {A : Matrix ι ι ℝ} {t : ℝ} :
    (t : ℂ) ∈ spectrum ℂ (cplx A) ↔ t ∈ spectrum ℝ A := by
  rw [mem_det, mem_det, ← cplx_one, ← cplx_smul, ← cplx_sub]
  have h (B : Matrix ι ι ℝ) : (cplx B).det = (B.det : ℂ) :=
    (Complex.ofRealHom.map_det B).symm
  rw [h, Complex.ofReal_eq_zero]

theorem inv_mem {K : Type*} [Field K] {A : Matrix ι ι K} {t : K} (ht : t ≠ 0) :
    t⁻¹ ∈ spectrum K A ↔ (1 - t • A).det = 0 := by
  have e : 1 - t • A = t • (t⁻¹ • (1 : Matrix ι ι K) - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [mem_det, e, Matrix.det_smul, mul_eq_zero]
  simp [ht]

end Spectral

end ConnectomeGain

