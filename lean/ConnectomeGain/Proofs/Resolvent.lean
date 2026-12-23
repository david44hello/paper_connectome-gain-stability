-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.GainPencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open Matrix

namespace ConnectomeGain

open Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Gain

/-- The axis lies in the resolvent set of the unperturbed generator. -/
theorem axis (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W))
    (δ : ι → ℝ) (ω : ℝ) :
    (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W))) ↔
      (1 - diagC δ * resolventM g W ω).det = 0) ∧
    (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • (W * (1 + diagonal δ)))) ↔
      (1 - resolventM g W ω * diagC δ).det = 0) ∧
    (1 - diagC δ * resolventM g W ω).det = (1 - resolventM g W ω * diagC δ).det := by
  let c : ℂ := 1 + Complex.I * ω
  let X := (g : ℂ) • cplx W
  have hu : (c • (1 : Matrix ι ι ℂ) - X).det ≠ 0 := by
    intro h
    have hz : Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • W)) := by
      rw [cplx_add, cplx_neg_one, cplx_smul, shift, mem_det]
      exact h
    simpa using hH _ hz
  have post : c ∈ spectrum ℂ ((1 + diagC δ) * X) ↔
      (1 - diagC δ * resolventM g W ω).det = 0 :=
    mem_det.trans (post_det X (diagC δ) c hu)
  have pre : c ∈ spectrum ℂ (X * (1 + diagC δ)) ↔ c ∈ spectrum ℂ ((1 + diagC δ) * X) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_mul_comm,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  have syl := Matrix.det_one_sub_mul_comm (diagC δ) (resolventM g W ω)
  refine ⟨?_, ?_, syl⟩
  · rw [cplx_add, cplx_neg_one, cplx_smul, cplx_mul, cplx_add, cplx_one, cplx_diag,
      shift, ← Matrix.mul_smul]
    exact post
  · rw [cplx_add, cplx_neg_one, cplx_smul, cplx_mul, cplx_add, cplx_one, cplx_diag,
      shift, ← Matrix.smul_mul, ← syl]
    exact pre.trans post

theorem radius (W : Matrix ι ι ℝ) (g : ℝ) (hH : IsHurwitz (-1 + g • W)) :
    destabAmp g W = (⨆ ω : ℝ, ssvReal (resolventM g W ω))⁻¹ := by
  unfold destabAmp ssvReal
  rw [ENNReal.inv_iSup]
  simp only [inv_inv]
  apply le_antisymm
  · refine le_iInf fun ω => le_iInf fun δ => le_iInf fun h =>
      iInf₂_le δ ⟨ω, (axis W g hH δ ω).1.mpr h⟩
  · refine le_iInf fun δ => le_iInf fun h => ?_
    obtain ⟨ω, hw⟩ := h
    exact iInf_le_of_le ω (iInf₂_le δ ((axis W g hH δ ω).1.mp hw))

omit [DecidableEq ι] in
/-- A finite row-sum bound justifies taking the supremum in the spectral norm. -/
theorem unit_bound (A : Matrix ι ι ℂ) (u : ι → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    Real.sqrt (∑ i, ‖(A *ᵥ u) i‖ ^ 2) ≤ opNorm2C A := by
  refine le_csSup ?_ ⟨u, hu, rfl⟩
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖A i j‖) ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change ∑ j, ‖x j‖ ^ 2 = 1 at hx
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hj : ‖x j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_eq hx
  exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith)

/-- A singular return difference gives a nonzero fixed vector for every
diagonal similarity. Normalize it in the Euclidean, not the product, norm. -/
theorem unit_fixed (M : Matrix ι ι ℂ) (δ d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : (1 - diagC δ * M).det = 0) :
    ∃ u : ι → ℂ, (∑ i, ‖u i‖ ^ 2) = 1 ∧
      (diagC δ * Matrix.of (fun i j => (d i : ℂ) * M i j / (d j : ℂ))) *ᵥ u = u := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at he
  let w := fun i => (d i : ℂ) * v i
  let N : Matrix ι ι ℂ := fun i j => (d i : ℂ) * M i j / (d j : ℂ)
  have hd' (i) : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hw : (diagC δ * N) *ᵥ w = w := by
    funext i
    have eq : (N *ᵥ w) i = (d i : ℂ) * (M *ᵥ v) i := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [N, w]
      field_simp [hd' j]
    rw [← Matrix.mulVec_mulVec, diagC, Matrix.mulVec_diagonal, eq, mul_left_comm]
    have hv' := congrFun he i
    rw [diagC, Matrix.mulVec_diagonal] at hv'
    exact congrArg (fun a => (d i : ℂ) * a) hv'.symm
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let a := ∑ j, ‖w j‖ ^ 2
  have ha : 0 < a := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr (mul_ne_zero (hd' i) hi)) 2⟩
  let r : ℂ := (Real.sqrt a : ℂ)⁻¹
  refine ⟨r • w, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    change ‖r‖ ^ 2 * a = 1
    rw [show ‖r‖ = (Real.sqrt a)⁻¹ by
      simp [r, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a)],
      inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  · change (diagC δ * N) *ᵥ (r • w) = r • w
    rw [Matrix.mulVec_smul, hw]

/-- The fixed-vector equation gives the usual structured singular value bound
for a completely general complex transfer matrix. -/
theorem ssv_bound (M : Matrix ι ι ℂ) :
    ssvReal M ≤ ENNReal.ofReal (muNormC M) := by
  unfold ssvReal
  rw [ENNReal.inv_iInf]
  refine iSup_le fun δ => ?_
  rw [ENNReal.inv_iInf]
  refine iSup_le fun hs => ?_
  obtain ⟨v, hv, _⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv
  obtain ⟨k, _, hmax⟩ := Finset.univ.exists_max_image (fun j => ‖δ j‖)
    ⟨i, Finset.mem_univ i⟩
  let m := ‖δ k‖
  have hm : 0 ≤ m := norm_nonneg _
  let N := fun d : ι → ℝ => Matrix.of (fun i j => (d i : ℂ) * M i j / (d j : ℂ))
  have hbound (d : ι → ℝ) (hd : ∀ j, 0 < d j) : 1 ≤ m * opNorm2C (N d) := by
    obtain ⟨u, hu, he⟩ := unit_fixed M δ d hd hs
    rw [← Matrix.mulVec_mulVec] at he
    have hsquare : 1 ≤ m ^ 2 * (∑ j, ‖(N d *ᵥ u) j‖ ^ 2) := by
      rw [← hu, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have huj : u j = (δ j : ℂ) * (N d *ᵥ u) j := by
        simpa only [diagC, Matrix.mulVec_diagonal] using congrFun he.symm j
      rw [huj, norm_mul, Complex.norm_real, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hmax j (Finset.mem_univ j)) 2) (sq_nonneg _)
    have ht := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (unit_bound _ _ hu) hm)
  have hp : 0 < m := hm.lt_of_ne fun h => by
    have hc := hbound (fun _ => 1) (fun _ => zero_lt_one)
    rw [← h, zero_mul] at hc
    exact zero_lt_one.not_ge hc
  have lo : m⁻¹ ≤ muNormC M := by
    refine le_csInf ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (inv_le_iff_one_le_mul₀' hp).mpr (hbound d hd)
  have hl : ENNReal.ofReal m ≤ linf δ := by
    change ENNReal.ofReal (‖δ k‖₊ : ℝ) ≤ linf δ
    rw [ENNReal.ofReal_coe_nnreal]
    exact le_iSup (fun j => (‖δ j‖₊ : ENNReal)) k
  calc
    (linf δ)⁻¹ ≤ (ENNReal.ofReal m)⁻¹ := ENNReal.inv_le_inv.mpr hl
    _ = ENNReal.ofReal m⁻¹ := (ENNReal.ofReal_inv_of_pos hp).symm
    _ ≤ ENNReal.ofReal (muNormC M) := ENNReal.ofReal_le_ofReal lo

end Gain

theorem thm3_3a_radius_proof (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (hH : IsHurwitz (-1 + g • W)) :
    (∀ (δ : ι → ℝ) (ω : ℝ),
      (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • ((1 + diagonal δ) * W))) ↔
        (1 - diagC δ * resolventM g W ω).det = 0) ∧
      (Complex.I * ω ∈ spectrum ℂ (cplx (-1 + g • (W * (1 + diagonal δ)))) ↔
        (1 - resolventM g W ω * diagC δ).det = 0) ∧
      (1 - diagC δ * resolventM g W ω).det = (1 - resolventM g W ω * diagC δ).det) ∧
    destabAmp g W = (⨆ ω : ℝ, ssvReal (resolventM g W ω))⁻¹ ∧
    ∀ ω : ℝ, ssvReal (resolventM g W ω) ≤ ENNReal.ofReal (muNormC (resolventM g W ω)) := by
  have _ := hg
  exact ⟨Gain.axis W g hH, Gain.radius W g hH, fun ω => Gain.ssv_bound (resolventM g W ω)⟩

end ConnectomeGain

