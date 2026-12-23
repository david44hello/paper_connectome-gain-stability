-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import ConnectomeGain.Proofs.Perron
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The contraction sandwich and the sign-cancellation ratio

* `α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)` for every real square matrix `W`.
  The first inequality compares an eigenvalue of the similar matrix `D W D⁻¹` with the
  Rayleigh quotient of its symmetric part; the second is Cauchy–Schwarz; the third builds,
  for every `t > ρ(|W|)`, positive vectors `r`, `ℓ` with `|W| r ≤ t r` and `|W|ᵀ ℓ ≤ t ℓ`
  (positive resolvents) and applies the Schur test to `D W D⁻¹` with `D = diag(√(ℓ/r))`.
* `χ_EI(W) = α_max(W)/ρ(|W|) ≤ 1`, and `χ_EI` is invariant under positive scaling.
-/

@[expose] public section

open Matrix

namespace ConnectomeGain

namespace Sandwich

open Spectral

/-! ## The Euclidean unit sphere -/

theorem sphere_compact {n : Type*} [Fintype n] : IsCompact {x : n → ℝ | x ⬝ᵥ x = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    have h := Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hx' : ∑ j, x j * x j = 1 := hx
    linarith

theorem sphere_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    {x : n → ℝ | x ⬝ᵥ x = 1}.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact ⟨Pi.single i 1, by simp⟩

theorem self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eq_zero_of_self {n : Type*} [Fintype n] {x : n → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have hi := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h' : ∑ j, x j * x j = 0 := h
  have h0 : x i * x i = 0 := le_antisymm (by linarith) (mul_self_nonneg _)
  simpa using h0

/-- Cauchy–Schwarz for the Euclidean norm. -/
theorem dot_le {n : Type*} [Fintype n] (x y : n → ℝ) : x ⬝ᵥ y ≤ nrm2 x * nrm2 y := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  simpa [nrm2, dotProduct, pow_two] using h

/-! ## Rayleigh quotients -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem rayleigh_bdd (H : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ => x ⬝ᵥ (H *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) :=
  sphere_compact.bddAbove_image
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn

omit [DecidableEq ι] in
/-- `xᵀ H x ≤ λ_max(H) ‖x‖²` for every vector `x`. -/
theorem rayleigh_le (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H * (x ⬝ᵥ x) := by
  rcases (self_nonneg x).eq_or_lt with h0 | hpos
  · rw [eq_zero_of_self h0.symm]
    simp
  · have hs : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
    have hss : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
    set s := Real.sqrt (x ⬝ᵥ x)
    have hu : (s⁻¹ • x) ⬝ᵥ (s⁻¹ • x) = 1 := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hss]
      field_simp
    have hle : (s⁻¹ • x) ⬝ᵥ (H *ᵥ (s⁻¹ • x)) ≤ rayleighMax H :=
      le_csSup (rayleigh_bdd H) ⟨s⁻¹ • x, hu, rfl⟩
    have hux : (s⁻¹ • x) ⬝ᵥ (H *ᵥ (s⁻¹ • x)) = s⁻¹ * s⁻¹ * (x ⬝ᵥ (H *ᵥ x)) := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have key : x ⬝ᵥ (H *ᵥ x) = (s⁻¹ • x) ⬝ᵥ (H *ᵥ (s⁻¹ • x)) * (s * s) := by
      rw [hux]
      field_simp
    rw [key, hss]
    exact mul_le_mul_of_nonneg_right hle hpos.le

omit [DecidableEq ι] in
/-- The quadratic form of `M` equals that of its symmetric part. -/
theorem symPart_form (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have h : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [symPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

/-- The real part of a complex eigenvalue of a real matrix is at most the largest eigenvalue
of its symmetric part. -/
theorem re_le_rayleigh (A : Matrix ι ι ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (cplx A)) :
    z.re ≤ rayleighMax (symPart A) := by
  obtain ⟨w, hw0, hw⟩ := mem_vec.mp hz
  set a : ι → ℝ := fun i => (w i).re with ha_def
  set b : ι → ℝ := fun i => (w i).im with hb_def
  have hre (i : ι) : (A *ᵥ a) i = z.re * a i - z.im * b i := by
    have h := congrArg Complex.re (congrFun hw i)
    simp only [mulVec, dotProduct, cplx, Matrix.map_apply, Complex.re_sum, Pi.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    simp only [mulVec, dotProduct, a, b]
    exact h
  have him (i : ι) : (A *ᵥ b) i = z.re * b i + z.im * a i := by
    have h := congrArg Complex.im (congrFun hw i)
    simp only [mulVec, dotProduct, cplx, Matrix.map_apply, Complex.im_sum, Pi.smul_apply,
      smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
    simp only [mulVec, dotProduct, a, b]
    exact h
  have key : a ⬝ᵥ (A *ᵥ a) + b ⬝ᵥ (A *ᵥ b) = z.re * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    simp only [dotProduct, hre, him, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hS : 0 < a ⬝ᵥ a + b ⬝ᵥ b := by
    rcases (add_nonneg (self_nonneg a) (self_nonneg b)).eq_or_lt with h0 | h0
    · exfalso
      have ha := eq_zero_of_self (le_antisymm (by linarith [self_nonneg b]) (self_nonneg a))
      have hb := eq_zero_of_self (le_antisymm (by linarith [self_nonneg a]) (self_nonneg b))
      apply hw0
      funext i
      apply Complex.ext
      · simpa [a] using congrFun ha i
      · simpa [b] using congrFun hb i
    · exact h0
  have hbound : z.re * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ rayleighMax (symPart A) * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    rw [← key, ← symPart_form A a, ← symPart_form A b, mul_add]
    exact add_le_add (rayleigh_le _ a) (rayleigh_le _ b)
  exact le_of_mul_le_mul_right hbound hS

/-- Every eigenvalue of `W` is an eigenvalue of `D W D⁻¹`. -/
theorem mem_scaled {W : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) {z : ℂ}
    (hz : z ∈ spectrum ℂ (cplx W)) : z ∈ spectrum ℂ (cplx (scaled d W)) := by
  obtain ⟨v, hv0, hv⟩ := mem_vec.mp hz
  have hdc (i : ι) : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
  refine mem_vec.mpr ⟨fun i => (d i : ℂ) * v i, ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with hi | hi
    · exact absurd hi (hdc i)
    · exact hi
  · funext i
    have hvi := congrFun hv i
    simp only [mulVec, dotProduct, cplx, scaled, scaledRect, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul] at hvi ⊢
    have e : ∑ j, ((d i * W i j / d j : ℝ) : ℂ) * ((d j : ℂ) * v j) =
        (d i : ℂ) * ∑ j, (W i j : ℂ) * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hdc j
      push_cast
      field_simp
    rw [e, hvi]
    ring

theorem specAbs_le_muHat [Nonempty ι] (W : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    specAbs W ≤ muHat d W := by
  obtain ⟨z, hz, hre⟩ := realizes (cplx W) (fun z => z.re)
  change z.re = specAbs W at hre
  rw [← hre]
  exact re_le_rayleigh _ (mem_scaled hd hz)

/-! ## The spectral norm -/

omit [DecidableEq ι] in
theorem opNorm_bdd (A : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ => nrm2 (A *ᵥ x)) '' {x | x ⬝ᵥ x = 1}) := by
  refine sphere_compact.bddAbove_image (Continuous.continuousOn ?_)
  unfold nrm2
  exact Real.continuous_sqrt.comp ((continuous_const.matrix_mulVec continuous_id).dotProduct
    (continuous_const.matrix_mulVec continuous_id))

theorem rayleigh_le_opNorm [Nonempty ι] (A : Matrix ι ι ℝ) :
    rayleighMax (symPart A) ≤ opNorm2 A := by
  refine csSup_le (sphere_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ⬝ᵥ x = 1 := hx
  show x ⬝ᵥ (symPart A *ᵥ x) ≤ opNorm2 A
  rw [symPart_form]
  calc x ⬝ᵥ (A *ᵥ x) ≤ nrm2 x * nrm2 (A *ᵥ x) := dot_le x (A *ᵥ x)
    _ = nrm2 (A *ᵥ x) := by rw [nrm2, hx', Real.sqrt_one, one_mul]
    _ ≤ opNorm2 A := le_csSup (opNorm_bdd A) ⟨x, hx, rfl⟩

omit [DecidableEq ι] in
/-- The Schur test with a single positive weight vector `p`. -/
theorem schur (B : Matrix ι ι ℝ) (p : ι → ℝ) (hp : ∀ i, 0 < p i) (t : ℝ) (ht : 0 ≤ t)
    (hrow : ∀ i, ∑ j, |B i j| * p j ≤ t * p i) (hcol : ∀ j, ∑ i, |B i j| * p i ≤ t * p j)
    (z : ι → ℝ) : (B *ᵥ z) ⬝ᵥ (B *ᵥ z) ≤ t ^ 2 * (z ⬝ᵥ z) := by
  have hg (i j : ι) : 0 ≤ |B i j| * (z j ^ 2 / p j) :=
    mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hp j).le)
  have hrowi (i : ι) :
      (B *ᵥ z) i * (B *ᵥ z) i ≤ t * p i * ∑ j, |B i j| * (z j ^ 2 / p j) := by
    have h1 : |(B *ᵥ z) i| ≤ ∑ j, |B i j| * |z j| := by
      calc |(B *ᵥ z) i| = |∑ j, B i j * z j| := rfl
        _ ≤ ∑ j, |B i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |B i j| * |z j| := by simp_rw [abs_mul]
    have h2 : (∑ j, |B i j| * |z j|) ^ 2 ≤
        (∑ j, |B i j| * p j) * ∑ j, |B i j| * (z j ^ 2 / p j) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _
        exact mul_nonneg (abs_nonneg _) (hp j).le
      · intro j _
        exact hg i j
      · intro j _
        apply le_of_eq
        have := (hp j).ne'
        rw [mul_pow, sq_abs, sq_abs]
        field_simp
        rw [sq_abs]
        ring
    calc (B *ᵥ z) i * (B *ᵥ z) i = |(B *ᵥ z) i| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (∑ j, |B i j| * |z j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ t * p i * ∑ j, |B i j| * (z j ^ 2 / p j) :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => hg i j)
  calc (B *ᵥ z) ⬝ᵥ (B *ᵥ z) = ∑ i, (B *ᵥ z) i * (B *ᵥ z) i := rfl
    _ ≤ ∑ i, t * p i * ∑ j, |B i j| * (z j ^ 2 / p j) := Finset.sum_le_sum fun i _ => hrowi i
    _ = t * ∑ j, (z j ^ 2 / p j) * ∑ i, |B i j| * p i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ ≤ t * ∑ j, (z j ^ 2 / p j) * (t * p j) := by
      apply mul_le_mul_of_nonneg_left _ ht
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hcol j) (div_nonneg (sq_nonneg _) (hp j).le)
    _ = t ^ 2 * (z ⬝ᵥ z) := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (hp j).ne'
      field_simp

theorem opNorm_le_of_sq [Nonempty ι] (B : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ z, (B *ᵥ z) ⬝ᵥ (B *ᵥ z) ≤ t ^ 2 * (z ⬝ᵥ z)) : opNorm2 B ≤ t := by
  refine csSup_le (sphere_nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ⬝ᵥ z = 1 := hz
  have h1 := h z
  rw [hz', mul_one] at h1
  calc nrm2 (B *ᵥ z) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt h1
    _ = t := Real.sqrt_sq ht

/-! ## Positive super-eigenvectors of `|W|` and `|W|ᵀ` -/

theorem mem_transpose {A : Matrix ι ι ℝ} {z : ℂ} (hz : z ∈ spectrum ℂ (cplx Aᵀ)) :
    z ∈ spectrum ℂ (cplx A) := by
  rw [mem_det] at hz ⊢
  have e : z • (1 : Matrix ι ι ℂ) - cplx Aᵀ = (z • (1 : Matrix ι ι ℂ) - cplx A)ᵀ := by
    rw [transpose_sub, transpose_smul, transpose_one]
    rfl
  rwa [e, det_transpose] at hz

theorem real_lt {A : Matrix ι ι ℝ} {t : ℝ} (h : specRad A < t) (x : ℝ)
    (hx : (x : ℂ) ∈ spectrum ℂ (cplx A)) : x < t := by
  have hn := norm_le hx
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  linarith [le_abs_self x]

theorem super_vec [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : ℝ)
    (ht : 0 < t) (hspec : ∀ x : ℝ, (x : ℂ) ∈ spectrum ℂ (cplx A) → x < t) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∀ i, (A *ᵥ r) i ≤ t * r i := by
  obtain ⟨y, hy, heq⟩ := positive_resolvent A hA t⁻¹ (inv_nonneg.mpr ht.le)
    (initial_segment A ht hspec)
  refine ⟨y, hy, fun i => ?_⟩
  have e1 : t⁻¹ * (A *ᵥ y) i = y i - 1 := by linarith [heq i]
  have e : (A *ᵥ y) i = t * (y i - 1) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [e, mul_sub]
  linarith

/-- For `t > ρ(|W|)` some positive diagonal scaling has `‖D W D⁻¹‖₂ ≤ t`. -/
theorem exists_scaling [Nonempty ι] (W : Matrix ι ι ℝ) (t : ℝ) (ht : specRad (absMat W) < t)
    (ht0 : 0 < t) : ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ nuHat d W ≤ t := by
  have hA : ∀ i j, 0 ≤ absMat W i j := fun i j => abs_nonneg (W i j)
  obtain ⟨r, hr, hrr⟩ := super_vec (absMat W) hA t ht0 (real_lt ht)
  obtain ⟨l, hl, hll⟩ := super_vec (absMat W)ᵀ (fun i j => hA j i) t ht0
    (fun x hx => real_lt ht x (mem_transpose hx))
  set d : ι → ℝ := fun i => Real.sqrt (l i / r i) with hd_def
  have hd : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (div_pos (hl i) (hr i))
  have hdd : ∀ i, d i * d i * r i = l i := fun i => by
    rw [hd_def]
    simp only
    rw [Real.mul_self_sqrt (div_pos (hl i) (hr i)).le]
    field_simp [(hr i).ne']
  refine ⟨d, hd, opNorm_le_of_sq _ t ht0.le (schur _ (fun i => d i * r i)
    (fun i => mul_pos (hd i) (hr i)) t ht0.le ?_ ?_)⟩
  · intro i
    have e : ∑ j, |scaled d W i j| * (d j * r j) = d i * (absMat W *ᵥ r) i := by
      simp only [scaled, scaledRect, mulVec, dotProduct, absMat, Matrix.map_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_div, abs_mul, abs_of_pos (hd i), abs_of_pos (hd j)]
      field_simp [(hd j).ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left (hrr i) (hd i).le
    linarith
  · intro j
    have e : d j * ∑ i, |scaled d W i j| * (d i * r i) = ((absMat W)ᵀ *ᵥ l) j := by
      simp only [scaled, scaledRect, mulVec, dotProduct, absMat, transpose_apply,
        Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_div, abs_mul, abs_of_pos (hd i), abs_of_pos (hd j), ← hdd i]
      field_simp [(hd j).ne']
    refine le_of_mul_le_mul_left ?_ (hd j)
    rw [e]
    calc ((absMat W)ᵀ *ᵥ l) j ≤ t * l j := hll j
      _ = d j * (t * (d j * r j)) := by rw [← hdd j]; ring

/-! ## Positive scaling -/

theorem smul_mem {A : Matrix ι ι ℝ} {c : ℝ} {z : ℂ} (hz : z ∈ spectrum ℂ (cplx A)) :
    (c : ℂ) * z ∈ spectrum ℂ (cplx (c • A)) := by
  obtain ⟨v, hv0, hv⟩ := mem_vec.mp hz
  exact mem_vec.mpr ⟨v, hv0, by rw [cplx_smul, smul_mulVec, hv, smul_smul]⟩

theorem specAbs_smul [Nonempty ι] (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    specAbs (c • A) = c * specAbs A := by
  apply le_antisymm
  · obtain ⟨z, hz, hre⟩ := realizes (cplx (c • A)) (fun z => z.re)
    change z.re = specAbs (c • A) at hre
    have hm := smul_mem (c := c⁻¹) hz
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hm
    have h := re_le hm
    rw [Complex.re_ofReal_mul] at h
    rw [← hre]
    calc z.re = c * (c⁻¹ * z.re) := by field_simp
      _ ≤ c * specAbs A := mul_le_mul_of_nonneg_left h hc.le
  · obtain ⟨z, hz, hre⟩ := realizes (cplx A) (fun z => z.re)
    change z.re = specAbs A at hre
    have h := re_le (smul_mem (c := c) hz)
    rw [Complex.re_ofReal_mul] at h
    rw [← hre]
    exact h

theorem norm_smul_pos {c : ℝ} (hc : 0 < c) (z : ℂ) : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]

theorem specRad_smul [Nonempty ι] (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    specRad (c • A) = c * specRad A := by
  apply le_antisymm
  · obtain ⟨z, hz, hn⟩ := realizes (cplx (c • A)) (fun z => ‖z‖)
    change ‖z‖ = specRad (c • A) at hn
    have hm := smul_mem (c := c⁻¹) hz
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hm
    have h := norm_le hm
    rw [norm_smul_pos (inv_pos.mpr hc)] at h
    rw [← hn]
    calc ‖z‖ = c * (c⁻¹ * ‖z‖) := by field_simp
      _ ≤ c * specRad A := mul_le_mul_of_nonneg_left h hc.le
  · obtain ⟨z, hz, hn⟩ := realizes (cplx A) (fun z => ‖z‖)
    change ‖z‖ = specRad A at hn
    have h := norm_le (smul_mem (c := c) hz)
    rw [norm_smul_pos hc] at h
    rw [← hn]
    exact h

omit [Fintype ι] [DecidableEq ι] in
theorem absMat_smul (W : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    absMat (c • W) = c • absMat W := by
  ext i j
  simp [absMat, abs_mul, abs_of_pos hc]

theorem nonempty_of_specRad (A : Matrix ι ι ℝ) (h : 0 < specRad A) : Nonempty ι := by
  by_contra hn
  have he : IsEmpty ι := not_nonempty_iff.mp hn
  have hempty : spectrum ℂ (cplx A) = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [mem_det, Matrix.det_isEmpty]
    exact one_ne_zero
  rw [specRad, hempty, Set.image_empty, Real.sSup_empty] at h
  exact lt_irrefl _ h

end Sandwich

open Sandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contraction sandwich `α_max(W) ≤ μ_{2,diag}(W) ≤ μ_{norm,diag}(W) ≤ ρ(|W|)`. -/
theorem thm1_1_sandwich_proof [Nonempty ι] (W : Matrix ι ι ℝ) :
    specAbs W ≤ muDiag W ∧ muDiag W ≤ muNorm W ∧ muNorm W ≤ specRad (absMat W) := by
  have hne : ({d : ι → ℝ | ∀ i, 0 < d i}).Nonempty := ⟨fun _ => 1, fun _ => one_pos⟩
  have hlow : ∀ b ∈ (fun d => muHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}, specAbs W ≤ b := by
    rintro _ ⟨d, hd, rfl⟩
    exact specAbs_le_muHat W hd
  have h1 : specAbs W ≤ muDiag W := le_csInf (hne.image _) hlow
  have h2 : muDiag W ≤ muNorm W := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (csInf_le ⟨specAbs W, hlow⟩ ⟨d, hd, rfl⟩).trans (rayleigh_le_opNorm _)
  have hbdd : BddBelow ((fun d => nuHat d W) '' {d : ι → ℝ | ∀ i, 0 < d i}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact Real.sqrt_nonneg _)
  have h3 : muNorm W ≤ specRad (absMat W) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have h0 : 0 ≤ specRad (absMat W) :=
      Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
    obtain ⟨d, hd, hnu⟩ := exists_scaling W t ht (h0.trans_lt ht)
    exact (csInf_le hbdd ⟨d, hd, rfl⟩).trans hnu
  exact ⟨h1, h2, h3⟩

/-- `χ_EI(W) ≤ 1`, and `χ_EI(cW) = χ_EI(W)` for `c > 0`. -/
theorem thm2_1_chi_proof (W : Matrix ι ι ℝ) (hρ : 0 < specRad (absMat W)) :
    chiEI W ≤ 1 ∧ ∀ c : ℝ, 0 < c → chiEI (c • W) = chiEI W := by
  have : Nonempty ι := nonempty_of_specRad _ hρ
  refine ⟨?_, fun c hc => ?_⟩
  · rw [chiEI, div_le_one hρ]
    obtain ⟨h1, h2, h3⟩ := thm1_1_sandwich_proof W
    exact h1.trans (h2.trans h3)
  · rw [chiEI, chiEI, absMat_smul W hc, specAbs_smul W hc, specRad_smul _ hc,
      mul_div_mul_left _ _ hc.ne']

end ConnectomeGain
