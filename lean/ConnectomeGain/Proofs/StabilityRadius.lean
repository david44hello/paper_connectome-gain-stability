-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.Abscissa
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Tactic.Linarith

public section

open Matrix

namespace ConnectomeGain

open Spectral Filter Topology Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Gain

open scoped Matrix.Norms.Operator in
/-- The spectral abscissa is continuous even when the rightmost root is
multiple. The lower estimate follows by testing the characteristic polynomial
at the old leading eigenvalue. -/
theorem continuous_abscissa [Nonempty ι] (M : ℝ → Matrix ι ι ℝ)
    (hc : Continuous (fun t => cplx (M t))) : Continuous (fun t => specAbs (M t)) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨z, hz, he⟩ := realizes (cplx (M a)) Complex.re
    change z.re = specAbs (M a) at he
    have hd : Continuous (fun t => ‖(z • (1 : Matrix ι ι ℂ) - cplx (M t)).det‖) :=
      (continuous_const.sub hc).matrix_det.norm
    have hlt : ‖(z • (1 : Matrix ι ι ℂ) - cplx (M a)).det‖ <
        (z.re - b) ^ Fintype.card ι := by
      rw [mem_det.mp hz, norm_zero]
      exact pow_pos (sub_pos.mpr (hb.trans_eq he.symm)) _
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
    by_contra! hn
    exact (not_le_of_gt ht) ((pow_le_pow_left₀ (sub_pos.mpr (hb.trans_eq he.symm)).le
      ((sub_le_sub_left hn z.re).trans (le_max_left _ _)) _).trans (Drift.gap_bound (M t) z))
  · intro b hb
    have hu := (upperHemicontinuous_spectrum ℂ (Matrix ι ι ℂ)).upperHemicontinuousAt (cplx (M a))
    have hw := hu.forall_isOpen {z : ℂ | z.re < b}
      (isOpen_lt Complex.continuous_re continuous_const)
      (fun _ hz => (re_le hz).trans_lt hb)
    filter_upwards [(hc.tendsto a).eventually hw] with t ht
    obtain ⟨z, hz, he⟩ := realizes (cplx (M t)) Complex.re
    exact he.symm.trans_lt (ht hz)

/-- A perturbation causing any loss of Hurwitz stability can be reduced
along its own ray until an eigenvalue lies exactly on the imaginary axis. -/
theorem boundary (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W))
    (δ : ι → ℝ) (h : ¬ IsHurwitz (-1 + g • ((1 + diagonal δ) * W))) :
    ∃ d : ι → ℝ, linf d ≤ linf δ ∧
      ∃ ω : ℝ, Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal d) * W))) := by
  unfold IsHurwitz at h
  push Not at h
  obtain ⟨z, hz, hp⟩ := h
  obtain ⟨v, hv, _⟩ := mem_vec.mp hz
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv
  let _ : Nonempty ι := ⟨i⟩
  let M := fun t : ℝ => -1 + g • ((1 + diagonal (t • δ)) * W)
  have hc : Continuous (fun t => specAbs (M t)) := by
    apply continuous_abscissa
    apply continuous_matrix
    intro j k
    simp only [M, cplx, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.diagonal_smul, smul_eq_mul]
    fun_prop
  have hzero : specAbs (M 0) ≤ 0 := by
    obtain ⟨w, hw, he⟩ := realizes (cplx (M 0)) Complex.re
    simp [M] at hw
    exact he.symm.trans_le (hH w hw).le
  have hone : 0 ≤ specAbs (M 1) := by simpa [M] using hp.trans (re_le hz)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (specAbs (M 0)) (specAbs (M 1)) from ⟨hzero, hone⟩)
  obtain ⟨zt, hzt, hreal⟩ := realizes (cplx (M t)) Complex.re
  have hr : zt.re = 0 := hreal.trans he
  have heq : Complex.I * (zt.im : ℂ) = zt := by apply Complex.ext <;> simp [hr]
  refine ⟨t • δ, ?_, zt.im, ?_⟩
  · refine iSup_le fun j => le_iSup_of_le j (ENNReal.coe_le_coe.mpr ?_)
    change ‖t * δ j‖₊ ≤ ‖δ j‖₊
    rw [nnnorm_mul]
    apply mul_le_of_le_one_left (by exact bot_le)
    exact_mod_cast (show ‖t‖ ≤ 1 by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  · rw [heq]
    exact hzt

end Gain

/-- The imaginary-axis radius equals the distance to all real diagonal
perturbations for which the generator fails to be Hurwitz. Both infima
use the extended nonnegative reals, including the empty-set case. -/
theorem thm3_3a_destabilization_proof (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g)
    (hH : IsHurwitz (-1 + g • W)) :
    destabAmp g W =
      ⨅ (δ : ι → ℝ) (_ : ¬ IsHurwitz (-1 + g • ((1 + diagonal δ) * W))), linf δ := by
  have _ := hg
  apply le_antisymm
  · refine le_iInf fun δ => le_iInf fun h => ?_
    obtain ⟨d, hd, he⟩ := Gain.boundary W g hH δ h
    exact (iInf₂_le d he).trans hd
  · refine le_iInf fun δ => le_iInf fun h => iInf₂_le δ ?_
    obtain ⟨ω, hω⟩ := h
    intro hH'
    simpa using hH' _ hω

end ConnectomeGain

