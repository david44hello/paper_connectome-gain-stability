-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.Matrix

/-!
# Rayleigh quotients, diagonal scalings and Cholesky certificates

The largest Rayleigh quotient `max {xᵀ H x : xᵀ x = 1}` is attained on the (compact) Euclidean unit
sphere. From this we derive:

* invariance of `‖D W D⁻¹‖₂` under column sign flips;
* the values of the diagonal contraction parameters at `W = -c I`;
* homogeneity of `μ_{2,diag}` and of the spectral abscissa under positive scaling;
* the reformulation of `g μ_{2,diag}(W) < 1` through a single positive diagonal scaling;
* the comparison of a signed matrix with its entrywise modulus;
* the Ritz-value estimates for symmetric matrices;
* the exact Cholesky criterion `μ̂_D(W) < μ ⟺ μ I - H(D) = L Lᵀ` with positive pivots, and its
  perturbed (floating-point certificate) version.
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace ConnectomeGain

namespace Rayleigh

section Sphere

variable {ι : Type*} [Fintype ι]

theorem dot_self_eq_sum (x : ι → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by
  simp [dotProduct, sq]

theorem dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dot_self_eq_sum]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem dot_self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_self_nonneg x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

theorem ne_zero_of_unit {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

theorem sq_le_dot_self (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [dot_self_eq_sum]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i)

theorem continuous_qf (H : Matrix ι ι ℝ) : Continuous fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

theorem isCompact_sphere : IsCompact {x : ι → ℝ | x ⬝ᵥ x = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
    intro x hx
    have hx' : x ⬝ᵥ x = 1 := hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have h := sq_le_dot_self x i
    rwa [hx'] at h

theorem sphere_nonempty [Nonempty ι] : ({x | x ⬝ᵥ x = 1} : Set (ι → ℝ)).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, by simp⟩

omit [Fintype ι] in
theorem posd_nonempty : ({d : ι → ℝ | ∀ i, 0 < d i}).Nonempty :=
  ⟨fun _ => 1, fun _ => one_pos⟩

theorem bddAbove_qf (H : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) :=
  isCompact_sphere.bddAbove_image (continuous_qf H).continuousOn

theorem le_rayleighMax (H : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H :=
  le_csSup (bddAbove_qf H) ⟨x, hx, rfl⟩

theorem rayleighMax_attained [Nonempty ι] (H : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (H *ᵥ x) = rayleighMax H := by
  obtain ⟨x, hx, hmax⟩ :=
    isCompact_sphere.exists_isMaxOn sphere_nonempty (continuous_qf H).continuousOn
  have hg : IsGreatest ((fun y : ι → ℝ => y ⬝ᵥ (H *ᵥ y)) '' {x | x ⬝ᵥ x = 1})
      (x ⬝ᵥ (H *ᵥ x)) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMaxOn_iff.mp hmax y hy
  exact ⟨x, hx, hg.csSup_eq.symm⟩

theorem rayleighMax_lt_iff [Nonempty ι] (H : Matrix ι ι ℝ) (μ : ℝ) :
    rayleighMax H < μ ↔ ∀ x : ι → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (H *ᵥ x) < μ := by
  constructor
  · intro h x hx
    exact (le_rayleighMax H hx).trans_lt h
  · intro h
    obtain ⟨x, hx, hxe⟩ := rayleighMax_attained H
    rw [← hxe]
    exact h x hx

theorem qf_le_rayleighMax (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos := dot_self_pos hx
  obtain ⟨r, hr_def⟩ : ∃ r, r = Real.sqrt (x ⬝ᵥ x) := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ Real.sqrt_pos.mpr hpos
  have hr0 : r ≠ 0 := hr.ne'
  have hr2 : r ^ 2 = x ⬝ᵥ x := hr_def ▸ Real.sq_sqrt hpos.le
  have hy : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
    field_simp
  have key := le_rayleighMax H hy
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at key
  rw [← hr2]
  calc x ⬝ᵥ (H *ᵥ x) = r ^ 2 * (r⁻¹ * (r⁻¹ * x ⬝ᵥ (H *ᵥ x))) := by field_simp
    _ ≤ r ^ 2 * rayleighMax H := mul_le_mul_of_nonneg_left key (by positivity)
    _ = rayleighMax H * r ^ 2 := mul_comm _ _

theorem qf_transpose (M : Matrix ι ι ℝ) (x : ι → ℝ) : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem qf_symPart (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symPart M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  unfold symPart
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, qf_transpose, smul_eq_mul]
  ring

omit [Fintype ι] in
theorem symPart_transpose (M : Matrix ι ι ℝ) : (symPart M)ᵀ = symPart M := by
  unfold symPart
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

omit [Fintype ι] in
theorem symPart_of_symm (M : Matrix ι ι ℝ) (h : Mᵀ = M) : symPart M = M := by
  unfold symPart
  rw [h, ← two_smul ℝ M, smul_smul]
  norm_num

omit [Fintype ι] in
theorem symPart_smul (c : ℝ) (M : Matrix ι ι ℝ) : symPart (c • M) = c • symPart M := by
  unfold symPart
  rw [transpose_smul, ← smul_add, smul_comm]

theorem sSup_image_eq_const {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ} {a : ℝ}
    (h : ∀ x ∈ s, f x = a) : sSup (f '' s) = a := by
  rw [Set.image_congr h, hs.image_const, csSup_singleton]

theorem sInf_image_eq_const {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ} {a : ℝ}
    (h : ∀ x ∈ s, f x = a) : sInf (f '' s) = a := by
  rw [Set.image_congr h, hs.image_const, csInf_singleton]

end Sphere

section Scalings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem qf_single (M : Matrix ι ι ℝ) (i : ι) :
    Pi.single i 1 ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
  simp

theorem diag_le_muHat (W : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (i : ι) :
    W i i ≤ muHat d W := by
  have h := le_rayleighMax (symPart (scaled d W)) (x := Pi.single i 1) (by simp)
  rw [qf_symPart, qf_single] at h
  simp only [scaled, scaledRect] at h
  rwa [mul_div_cancel_left₀ _ (hd i).ne'] at h

theorem bddBelow_muHat [Nonempty ι] (W : Matrix ι ι ℝ) :
    BddBelow ((fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨W i i, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact diag_le_muHat W d hd i

theorem muDiag_le_muHat [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    muDiag W ≤ muHat d W :=
  csInf_le (bddBelow_muHat W) ⟨d, hd, rfl⟩

theorem qf_shift (μ : ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((μ • (1 : Matrix ι ι ℝ) - H) *ᵥ x) = μ * (x ⬝ᵥ x) - x ⬝ᵥ (H *ᵥ x) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem scaled_mul_diagonal (W : Matrix ι ι ℝ) (d s : ι → ℝ) :
    scaled d (W * diagonal s) = scaled d W * diagonal s := by
  ext i j
  simp only [scaled, scaledRect, mul_diagonal]
  ring

theorem diagonal_sign_dot (s : ι → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) (x : ι → ℝ) :
    (diagonal s *ᵥ x) ⬝ᵥ (diagonal s *ᵥ x) = x ⬝ᵥ x := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hs j with h | h <;> rw [h] <;> ring

theorem diagonal_sign_invol (s : ι → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) (x : ι → ℝ) :
    diagonal s *ᵥ (diagonal s *ᵥ x) = x := by
  funext j
  simp only [mulVec_diagonal]
  rcases hs j with h | h <;> rw [h] <;> ring

theorem opNorm2_mul_signs (A : Matrix ι ι ℝ) (s : ι → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    opNorm2 (A * diagonal s) = opNorm2 A := by
  unfold opNorm2
  have hmap : (fun x : ι → ℝ => diagonal s *ᵥ x) '' {x | x ⬝ᵥ x = 1} = {x | x ⬝ᵥ x = 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show (diagonal s *ᵥ x) ⬝ᵥ (diagonal s *ᵥ x) = 1
      rw [diagonal_sign_dot s hs]
      exact hx
    · intro hy
      refine ⟨diagonal s *ᵥ y, ?_, diagonal_sign_invol s hs y⟩
      show (diagonal s *ᵥ y) ⬝ᵥ (diagonal s *ᵥ y) = 1
      rw [diagonal_sign_dot s hs]
      exact hy
  have hfun : (fun x : ι → ℝ => nrm2 ((A * diagonal s) *ᵥ x)) =
      (fun x : ι → ℝ => nrm2 (A *ᵥ x)) ∘ (fun x : ι → ℝ => diagonal s *ᵥ x) := by
    funext x
    simp only [Function.comp_apply, mulVec_mulVec]
  rw [hfun, Set.image_comp, hmap]

omit [Fintype ι] in
theorem scaled_neg_smul_one (c : ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    scaled d (-(c • (1 : Matrix ι ι ℝ))) = -(c • (1 : Matrix ι ι ℝ)) := by
  ext i j
  simp only [scaled, scaledRect, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rcases eq_or_ne i j with rfl | h
  · simp only [ite_true, mul_one]
    field_simp [(hd i).ne']
  · simp [h]

theorem qf_neg_smul_one (c : ℝ) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ ((-(c • (1 : Matrix ι ι ℝ))) *ᵥ x) = -c := by
  rw [neg_mulVec, smul_mulVec, one_mulVec, dotProduct_neg, dotProduct_smul, hx, smul_eq_mul,
    mul_one]

theorem nrm2_neg_smul_one {c : ℝ} (hc : 0 < c) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) :
    nrm2 ((-(c • (1 : Matrix ι ι ℝ))) *ᵥ x) = c := by
  unfold nrm2
  rw [neg_mulVec, smul_mulVec, one_mulVec, neg_dotProduct, dotProduct_neg, neg_neg,
    smul_dotProduct, dotProduct_smul, hx, smul_eq_mul, smul_eq_mul, mul_one]
  exact Real.sqrt_mul_self hc.le

omit [Fintype ι] in
theorem neg_smul_one_transpose (c : ℝ) :
    (-(c • (1 : Matrix ι ι ℝ)))ᵀ = -(c • (1 : Matrix ι ι ℝ)) := by
  rw [transpose_neg, transpose_smul, transpose_one]

omit [Fintype ι] [DecidableEq ι] in
theorem scaled_smul (c : ℝ) (d : ι → ℝ) (W : Matrix ι ι ℝ) :
    scaled d (c • W) = c • scaled d W := by
  ext i j
  simp only [scaled, scaledRect, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem rayleighMax_smul (H : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    rayleighMax (c • H) = c * rayleighMax H := by
  unfold rayleighMax
  have h : (fun x : ι → ℝ => x ⬝ᵥ ((c • H) *ᵥ x)) '' {x | x ⬝ᵥ x = 1} =
      c • ((fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
    rw [← Set.image_smul, Set.image_image]
    simp only [smul_mulVec, dotProduct_smul]
  rw [h, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

omit [DecidableEq ι] in
theorem muDiag_smul (W : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    muDiag (c • W) = c * muDiag W := by
  unfold muDiag
  have h : (fun d => muHat d (c • W)) '' {d : ι → ℝ | ∀ i, 0 < d i} =
      c • ((fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    funext d
    show rayleighMax (symPart (scaled d (c • W))) = c • rayleighMax (symPart (scaled d W))
    rw [scaled_smul, symPart_smul, rayleighMax_smul _ hc.le, smul_eq_mul]
  rw [h, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

theorem specAbs_smul (W : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    specAbs (c • W) = c * specAbs W := by
  unfold specAbs
  have hcplx : cplx (c • W) = (c : ℂ) • cplx W := by
    ext i j
    simp [cplx]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hspec : spectrum ℂ (cplx (c • W)) = (c : ℂ) • spectrum ℂ (cplx W) := by
    rw [hcplx]
    have := spectrum.unit_smul_eq_smul (R := ℂ) (cplx W) (Units.mk0 (c : ℂ) hc0)
    simpa using this
  have himg : (fun z : ℂ => z.re) '' ((c : ℂ) • spectrum ℂ (cplx W)) =
      c • ((fun z : ℂ => z.re) '' spectrum ℂ (cplx W)) := by
    ext t
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.re, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(c : ℂ) * z, ⟨z, hz, rfl⟩, by simp⟩
  rw [hspec, himg, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

omit [DecidableEq ι] in
theorem qf_le_abs (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ (fun i => |x i|) ⬝ᵥ (absMat M *ᵥ fun i => |x i|) := by
  simp only [dotProduct, mulVec, absMat, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc x i * (M i j * x j) ≤ |x i * (M i j * x j)| := le_abs_self _
    _ = |x i| * (|M i j| * |x j|) := by rw [abs_mul, abs_mul]

omit [DecidableEq ι] in
theorem abs_unit {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = 1 := by
  rw [← hx]
  simp only [dotProduct, abs_mul_abs_self]

omit [Fintype ι] [DecidableEq ι] in
theorem absMat_scaled (W : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    absMat (scaled d W) = scaled d (absMat W) := by
  ext i j
  simp only [absMat, scaled, scaledRect, Matrix.map_apply, abs_div, abs_mul,
    abs_of_pos (hd i), abs_of_pos (hd j)]

omit [DecidableEq ι] in
theorem muHat_le_abs [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    muHat d W ≤ muHat d (absMat W) := by
  apply csSup_le (sphere_nonempty.image _)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ⬝ᵥ x = 1 := hx
  dsimp only
  rw [qf_symPart]
  refine (qf_le_abs _ x).trans ?_
  rw [absMat_scaled W d hd, ← qf_symPart]
  exact le_rayleighMax _ (abs_unit hx')

theorem orth_dot (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (w : ι → ℝ) :
    (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := by
  conv_lhs => arg 1; rw [mulVec_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

end Scalings

section Cholesky

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
theorem qf_mul_transpose (L : Matrix ι ι ℝ) (y : ι → ℝ) :
    y ⬝ᵥ ((L * Lᵀ) *ᵥ y) = (Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem det_posChol_ne_zero {L : Matrix ι ι ℝ} (hL : IsPosCholFactor L) : L.det ≠ 0 := by
  have htri : L.IsLowerTriangular := fun i j hij =>
    hL.1 i j (OrderDual.toDual_lt_toDual.mp hij)
  rw [det_of_isLowerTriangular L htri]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hL.2 i).ne'

theorem posChol_qf_pos {L : Matrix ι ι ℝ} (hL : IsPosCholFactor L) {y : ι → ℝ} (hy : y ≠ 0) :
    0 < y ⬝ᵥ ((L * Lᵀ) *ᵥ y) := by
  rw [qf_mul_transpose]
  apply dot_self_pos
  intro h
  apply hy
  exact eq_zero_of_mulVec_eq_zero (by rw [det_transpose]; exact det_posChol_ne_zero hL) h

theorem chol_exists (S : Matrix ι ι ℝ) (hSymm : Sᵀ = S)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    ∃ L : Matrix ι ι ℝ, IsPosCholFactor L ∧ S = L * Lᵀ := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a => Finset.univ.filter (· ≤ a)) (fun a x => by simp)
  have hS : S.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · unfold Matrix.IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial]
      exact hSymm
    · rw [star_trivial]
      exact hpos x hx
  obtain ⟨Li, hLi⟩ : ∃ Li, Li = LDL.lowerInv hS := ⟨_, rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ Lo, Lo = LDL.lower hS := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = LDL.diagEntries hS := ⟨_, rfl⟩
  have hLi_tri : Li.IsLowerTriangular := hLi ▸ LDL.isLowerTriangular_lowerInv hS
  have hLo_tri : Lo.IsLowerTriangular := hLo ▸ LDL.isLowerTriangular_lower hS
  have hLi_det : IsUnit Li.det := hLi ▸ isUnit_det_of_invertible (LDL.lowerInv hS)
  have hLoLi : Lo * Li = 1 := by
    rw [hLo, hLi]
    exact nonsing_inv_mul _ (isUnit_det_of_invertible (LDL.lowerInv hS))
  have hLo_det : Lo.det ≠ 0 := by
    intro h
    have := congrArg det hLoLi
    rw [det_mul, det_one, h, zero_mul] at this
    exact zero_ne_one this
  have hLo_diag : ∀ i, Lo i i ≠ 0 := hLo_tri.det_ne_zero_iff.mp hLo_det
  have hLi_diag : ∀ i, Li i i ≠ 0 := hLi_tri.det_ne_zero_iff.mp hLi_det.ne_zero
  have hD : ∀ i, 0 < D i := by
    intro i
    have h1 : LDL.diag hS = LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ :=
      LDL.diag_eq_lowerInv_conj hS
    have h2 : D i = (Li * S * Liᴴ) i i := by
      rw [hLi, ← h1, hDdef]
      exact (diagonal_apply_eq _ _).symm
    rw [h2, conjTranspose_eq_transpose_of_trivial, mul_mul_apply, transpose_transpose]
    apply hpos
    intro h0
    exact hLi_diag i (by simpa using congrFun h0 i)
  have hfact : Lo * diagonal D * Loᴴ = S := by
    rw [hLo, hDdef]
    exact LDL.lower_conj_diag hS
  let σ : ι → ℝ := fun j => if 0 < Lo j j then 1 else -1
  let e : ι → ℝ := fun j => Real.sqrt (D j) * σ j
  refine ⟨Lo * diagonal e, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [mul_diagonal, hLo_tri (OrderDual.toDual_lt_toDual.mpr hij), zero_mul]
  · intro i
    rw [mul_diagonal]
    have hsq : 0 < Real.sqrt (D i) := Real.sqrt_pos.mpr (hD i)
    by_cases h : 0 < Lo i i
    · simp only [e, σ, h, ↓reduceIte, mul_one]
      exact mul_pos h hsq
    · have h' : Lo i i < 0 := lt_of_le_of_ne (not_lt.mp h) (hLo_diag i)
      simp only [e, σ, h, ↓reduceIte]
      nlinarith
  · have hee : diagonal e * diagonal e = diagonal D := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext j
      have hσ : σ j * σ j = 1 := by
        simp only [σ]
        split_ifs <;> norm_num
      calc e j * e j = (Real.sqrt (D j) * Real.sqrt (D j)) * (σ j * σ j) := by
            simp only [e]; ring
        _ = D j := by rw [Real.mul_self_sqrt (hD j).le, hσ, mul_one]
    rw [← hfact, conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose,
      Matrix.mul_assoc Lo (diagonal e), ← Matrix.mul_assoc (diagonal e) (diagonal e), hee,
      ← Matrix.mul_assoc]

end Cholesky

end Rayleigh

open Rayleigh

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Column sign flips leave `‖D W D⁻¹‖₂` invariant. -/
theorem thm1_1_dale_invariance_proof (W : Matrix ι ι ℝ) (d : ι → ℝ) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    nuHat d (W * diagonal s) = nuHat d W := by
  unfold nuHat
  rw [scaled_mul_diagonal]
  exact opNorm2_mul_signs _ s hs

/-- At `W = -c I`, `c > 0`: `μ_{2,diag}(W) = -c` and `μ_{norm,diag}(W) = c`. -/
theorem thm1_1_example_proof [Nonempty ι] (c : ℝ) (hc : 0 < c) :
    muDiag (-(c • (1 : Matrix ι ι ℝ))) = -c ∧ muNorm (-(c • (1 : Matrix ι ι ℝ))) = c := by
  constructor
  · refine sInf_image_eq_const posd_nonempty fun d hd => ?_
    show rayleighMax (symPart (scaled d (-(c • (1 : Matrix ι ι ℝ))))) = -c
    rw [scaled_neg_smul_one c d hd, symPart_of_symm _ (neg_smul_one_transpose c)]
    exact sSup_image_eq_const sphere_nonempty fun x hx => qf_neg_smul_one c hx
  · refine sInf_image_eq_const posd_nonempty fun d hd => ?_
    show opNorm2 (scaled d (-(c • (1 : Matrix ι ι ℝ)))) = c
    rw [scaled_neg_smul_one c d hd]
    exact sSup_image_eq_const sphere_nonempty fun x hx => nrm2_neg_smul_one hc hx

/-- Positive homogeneity of `μ_{2,diag}` and of the spectral abscissa; ratios are scale-free. -/
theorem thm1_2_scale_proof (W : Matrix ι ι ℝ) (W₂ : Matrix κ κ ℝ) (c : ℝ) (hc : 0 < c) :
    muDiag (c • W) = c * muDiag W ∧ specAbs (c • W) = c * specAbs W ∧
      muDiag (c • W) / muDiag (c • W₂) = muDiag W / muDiag W₂ := by
  refine ⟨muDiag_smul W hc, specAbs_smul W hc, ?_⟩
  rw [muDiag_smul W hc, muDiag_smul W₂ hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- `g μ_{2,diag}(W) < 1` iff some positive diagonal scaling has `g μ̂_D(W) < 1`. -/
theorem thm1_3_equiv_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) :
    g * muDiag W < 1 ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ g * muHat d W < 1 := by
  constructor
  · intro h
    have h' : muDiag W < 1 / g := by
      rw [lt_div_iff₀ hg]
      linarith [mul_comm g (muDiag W)]
    obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (posd_nonempty.image _) h'
    refine ⟨d, hd, ?_⟩
    rw [lt_div_iff₀ hg] at hlt
    linarith [mul_comm g (muHat d W)]
  · rintro ⟨d, hd, h⟩
    calc g * muDiag W ≤ g * muHat d W :=
          mul_le_mul_of_nonneg_left (muDiag_le_muHat W d hd) hg.le
      _ < 1 := h

/-- The entrywise modulus gives an upper bound on the signed diagonal contraction parameter. -/
theorem sec3_unsigned_upper_bound_proof [Nonempty ι] (W : Matrix ι ι ℝ) :
    (∀ d : ι → ℝ, (∀ i, 0 < d i) → muHat d W ≤ muHat d (absMat W)) ∧
      muDiag W ≤ muDiag (absMat W) := by
  refine ⟨fun d hd => muHat_le_abs W d hd, ?_⟩
  apply le_csInf (posd_nonempty.image _)
  rintro _ ⟨d, hd, rfl⟩
  exact (muDiag_le_muHat W d hd).trans (muHat_le_abs W d hd)

/-- Ritz values of a symmetric matrix: an eigenvalue lies within the residual norm, and the
Rayleigh quotient of a unit vector is at most the largest eigenvalue. -/
theorem thm1_5_ritz_proof [Nonempty ι] (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (v : ι → ℝ)
    (hv : v ⬝ᵥ v = 1) (lh : ℝ) :
    (∃ μ ∈ spectrum ℝ H, |μ - lh| ≤ nrm2 (H *ᵥ v - lh • v)) ∧
      (lh = v ⬝ᵥ (H *ᵥ v) → lh ≤ rayleighMax H) := by
  refine ⟨?_, fun h => h ▸ le_rayleighMax H hv⟩
  have hHerm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hH
  have h0 := hHerm.spectral_theorem
  have hUtU := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hUUt := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hmem := hHerm.eigenvalues_mem_spectrum_real
  rw [Unitary.conjStarAlgAut_apply] at h0
  have hlam : (RCLike.ofReal ∘ hHerm.eigenvalues : ι → ℝ) = hHerm.eigenvalues := by
    funext i
    simp
  rw [hlam] at h0
  generalize hHerm.eigenvalues = lam at h0 hmem
  simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    at h0 hUtU hUUt
  generalize (hHerm.eigenvectorUnitary : Matrix ι ι ℝ) = U at h0 hUtU hUUt
  have hUH : Uᵀ * H = diagonal lam * Uᵀ := by
    conv_lhs => rw [h0]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun j => |lam j - lh|)
    Finset.univ_nonempty
  refine ⟨lam k, hmem k, ?_⟩
  apply Real.abs_le_sqrt
  set c := Uᵀ *ᵥ v with hc
  have he : Uᵀ *ᵥ (H *ᵥ v - lh • v) = fun j => (lam j - lh) * c j := by
    rw [mulVec_sub, mulVec_mulVec, hUH, ← mulVec_mulVec, mulVec_smul]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, hc]
    ring
  have hcc : c ⬝ᵥ c = 1 := by rw [hc, orth_dot U hUUt, hv]
  rw [← orth_dot U hUUt, he]
  calc (lam k - lh) ^ 2 = (lam k - lh) ^ 2 * (c ⬝ᵥ c) := by rw [hcc, mul_one]
    _ ≤ (fun j => (lam j - lh) * c j) ⬝ᵥ (fun j => (lam j - lh) * c j) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : (lam k - lh) ^ 2 ≤ (lam j - lh) ^ 2 := sq_le_sq.mpr (hk j (Finset.mem_univ j))
      calc (lam k - lh) ^ 2 * (c j * c j) ≤ (lam j - lh) ^ 2 * (c j * c j) :=
            mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
        _ = (lam j - lh) * c j * ((lam j - lh) * c j) := by ring

/-- Exact Cholesky criterion: `μ̂_D(W) < μ` iff `μ I - H(D)` has a Cholesky factor with
positive pivots. -/
theorem thm1_5_cholesky_exact_proof [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (μ : ℝ) :
    muDiag W ≤ muHat d W ∧
      (muHat d W < μ ↔ ∃ L : Matrix ι ι ℝ, IsPosCholFactor L ∧
        μ • (1 : Matrix ι ι ℝ) - symPart (scaled d W) = L * Lᵀ) := by
  refine ⟨muDiag_le_muHat W d hd, ⟨fun hlt => ?_, ?_⟩⟩
  · apply chol_exists
    · rw [transpose_sub, transpose_smul, transpose_one, symPart_transpose]
    · intro x hx
      rw [qf_shift]
      have h1 : x ⬝ᵥ (symPart (scaled d W) *ᵥ x) ≤ muHat d W * (x ⬝ᵥ x) :=
        qf_le_rayleighMax _ x
      have h2 : muHat d W * (x ⬝ᵥ x) < μ * (x ⬝ᵥ x) := mul_lt_mul_of_pos_right hlt (dot_self_pos hx)
      linarith
  · rintro ⟨L, hL, hS⟩
    show rayleighMax (symPart (scaled d W)) < μ
    rw [rayleighMax_lt_iff]
    intro x hx
    have h := posChol_qf_pos hL (ne_zero_of_unit hx)
    rw [← hS, qf_shift, hx] at h
    linarith

/-- The floating-point Cholesky certificate, real-arithmetic step: the perturbation bounds give
`μ_{2,diag}(W) ≤ μ̂_D(W) < U`. -/
theorem thm1_5_float_certificate_proof [LinearOrder ι] [Nonempty ι] (W : Matrix ι ι ℝ)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (μ₀ γ εH U : ℝ) (L A₀ ΔA : Matrix ι ι ℝ)
    (hL : IsPosCholFactor L)
    (hfact : L * Lᵀ = A₀ + ΔA) (hΔ : QFBound ΔA (γ * frobSq L))
    (hform : QFBound (A₀ - (μ₀ • (1 : Matrix ι ι ℝ) - symPart (scaled d W))) εH)
    (hU : μ₀ + γ * frobSq L + εH ≤ U) :
    muDiag W ≤ muHat d W ∧ muHat d W < U := by
  refine ⟨muDiag_le_muHat W d hd, ?_⟩
  show rayleighMax (symPart (scaled d W)) < U
  rw [rayleighMax_lt_iff]
  intro y hy
  have hpos := posChol_qf_pos hL (ne_zero_of_unit hy)
  rw [hfact, add_mulVec, dotProduct_add] at hpos
  have h1 := abs_le.mp (hΔ y)
  have h2 := abs_le.mp (hform y)
  rw [hy, mul_one] at h1 h2
  rw [sub_mulVec, dotProduct_sub, qf_shift, hy, mul_one] at h2
  linarith [h1.1, h1.2, h2.1, h2.2]

end ConnectomeGain
