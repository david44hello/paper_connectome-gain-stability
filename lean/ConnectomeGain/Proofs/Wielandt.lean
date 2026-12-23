-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.Perron
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Matrix

namespace ConnectomeGain

open Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Balance

/-- No strictly positive test vector has every row ratio above the spectral radius. -/
theorem no_strict [Nonempty ι] (A : Matrix ι ι ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hr : 0 < specRad A) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (he : ∀ i, specRad A * x i < (A *ᵥ x) i) : False := by
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun i => (A *ᵥ x) i / x i)
    Finset.univ_nonempty
  let t := (A *ᵥ x) k / x k
  have ht : specRad A < t := (lt_div_iff₀ (hx k)).mpr (he k)
  have ht0 := hr.trans ht
  have hseg := initial_segment A ht0 (fun z hz => lt_of_le_of_lt
    (show z ≤ specRad A by simpa using (Complex.re_le_norm _).trans (norm_le hz)) ht)
  obtain ⟨y, hy, hsol⟩ := positive_resolvent A ha t⁻¹ (by positivity) hseg
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => x j / y j)
    Finset.univ_nonempty
  let c := x i / y i
  have hc : 0 < c := div_pos (hx i) (hy i)
  have hi : c * y i = x i := div_mul_cancel₀ _ (hy i).ne'
  have hlt : (A *ᵥ y) i < t * y i := by
    have h := hsol i
    field_simp at h
    linarith
  have hbad : t * x i < t * x i := calc
    t * x i ≤ (A *ᵥ x) i := (le_div_iff₀ (hx i)).mp (hk i (Finset.mem_univ _))
    _ ≤ c * (A *ᵥ y) i := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mul_left_comm c]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy j)).mp (hmax j hj)) (ha i j)
    _ < c * (t * y i) := mul_lt_mul_of_pos_left hlt hc
    _ = t * x i := by rw [mul_left_comm, hi]
  exact hbad.false

/-- A finite sum of powers propagates strict positivity to all coordinates
and commutes with the original matrix. -/
theorem positive_poly (A : Matrix ι ι ℝ) (hir : A.IsIrreducible) :
    ∃ P : Matrix ι ι ℝ, (∀ i j, 0 < P i j) ∧ A * P = P * A := by
  choose k _ hk using (Matrix.isIrreducible_iff_exists_pow_pos hir.nonneg).mp hir
  refine ⟨∑ i, ∑ j, A ^ k i j, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sum_apply]
    have hnn (a b) : 0 ≤ (A ^ k a b) i j := Matrix.pow_apply_nonneg hir.nonneg _ _ _
    exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hnn a b)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => hnn i b)
        ⟨j, Finset.mem_univ _, hk i j⟩⟩
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (pow_succ' A (k i j)).symm.trans (pow_succ A (k i j))

omit [DecidableEq ι] in
theorem all_pos {P : Matrix ι ι ℝ} (hp : ∀ i j, 0 < P i j)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) (i : ι) : 0 < (P *ᵥ x) i := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp i k).le (hx k))
    ⟨j, Finset.mem_univ _, mul_pos (hp i j) ((hx j).lt_of_ne hj.symm)⟩

/-- Rigidity at the Perron root. Multiplying any nonzero slack by the
positive polynomial would give strict inequalities in every row. -/
theorem rigid (A : Matrix ι ι ℝ) (hir : A.IsIrreducible) (hr : 0 < specRad A)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) (h : specRad A • x ≤ A *ᵥ x) :
    A *ᵥ x = specRad A • x ∧ ∀ i, 0 < x i := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hn
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨P, hp, hc⟩ := positive_poly A hir
  have eq : A *ᵥ x = specRad A • x := by
    by_contra hne
    refine no_strict A hir.nonneg hr (P *ᵥ x) (all_pos hp x hx hn) ?_
    intro i
    have hv := all_pos hp (A *ᵥ x - specRad A • x) (sub_nonneg.mpr h) (sub_ne_zero.mpr hne) i
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hc,
      ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_pos] at hv
    exact hv
  refine ⟨eq, ?_⟩
  intro i
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hir.nonneg).mp hir i j
  have hpow (n : ℕ) : (A ^ n) *ᵥ x = specRad A ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hpos : 0 < ((A ^ k) *ᵥ x) i :=
    Finset.sum_pos' (fun a _ => mul_nonneg (Matrix.pow_apply_nonneg hir.nonneg _ _ _) (hx a))
      ⟨j, Finset.mem_univ _, mul_pos hk ((hx j).lt_of_ne hj.symm)⟩
  rw [hpow, Pi.smul_apply, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hr.le _)

/-- Equality in the row triangle inequalities forces a consistent choice
of real signs. No assumption of simplicity or a spectral gap is needed. -/
theorem signs (W : Matrix ι ι ℝ) (hir : (absMat W).IsIrreducible)
    (hr : 0 < specRad (absMat W)) (heig : (specRad (absMat W) : ℂ) ∈ spectrum ℂ (cplx W)) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i j, s i * W i j * s j = |W i j| := by
  obtain ⟨v, hv, he⟩ := mem_vec.mp (real_mem.mp heig)
  let x := fun i => |v i|
  let s := fun i => if 0 ≤ v i then (1 : ℝ) else -1
  have hs (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have heq (i) : s i * v i = x i := by
    unfold s x
    split
    · next hi => rw [one_mul, abs_of_nonneg hi]
    · next hi => rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
  have hrow (i) : specRad (absMat W) * x i = ∑ j, s i * W i j * v j := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change _ = s i * (W *ᵥ v) i
    rw [he, Pi.smul_apply, smul_eq_mul, mul_left_comm (s i), heq]
  have hterm (i j) : s i * W i j * v j ≤ absMat W i j * x j := by
    have hsi : |s i| = 1 := by rcases hs i with hp | hp <;> simp [hp]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, hsi, one_mul]
    exact le_rfl
  have hn : x ≠ 0 := by
    intro h
    apply hv
    funext i
    exact abs_eq_zero.mp (congrFun h i)
  have hle : specRad (absMat W) • x ≤ absMat W *ᵥ x := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, hrow]
    exact Finset.sum_le_sum fun j _ => hterm i j
  obtain ⟨he', hx⟩ := rigid _ hir hr x (fun i => abs_nonneg _) hn hle
  refine ⟨s, hs, ?_⟩
  intro i j
  have heij : s i * W i j * v j = absMat W i j * x j := by
    by_contra hne
    have hlt : (∑ k, s i * W i k * v k) < (absMat W *ᵥ x) i :=
      Finset.sum_lt_sum (fun k _ => hterm i k)
        ⟨j, Finset.mem_univ _, (hterm i j).lt_of_ne hne⟩
    rw [he', Pi.smul_apply, smul_eq_mul, hrow] at hlt
    exact hlt.false
  have hmul : s j * x j = v j := by
    rw [← heq]
    rcases hs j with hp | hp <;> simp [hp]
  apply mul_right_cancel₀ (hx j).ne'
  rw [mul_assoc _ (s j), hmul, heij]
  rfl

end Balance

/-- The real-matrix instance of Wielandt rigidity with a positive peripheral eigenvalue. -/
theorem wielandt_instance (W : Matrix ι ι ℝ) (hirr : (absMat W).IsIrreducible)
    (hρ : 0 < specRad (absMat W)) :
    (specRad (absMat W) : ℂ) ∈ spectrum ℂ (cplx W) →
      specRad W = specRad (absMat W) →
      ∃ U : ι → ℂ, (∀ i, ‖U i‖ = 1) ∧ ∀ i j, (W i j : ℂ) = U i * ((|W i j| : ℝ) : ℂ) * (U j)⁻¹ := by
  intro he _
  obtain ⟨s, hs, hsign⟩ := Balance.signs W hirr hρ he
  refine ⟨fun i => (s i : ℂ), fun i => ?_, fun i j => ?_⟩
  · rcases hs i with hi | hi <;> simp [hi]
  · rw [← hsign]
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> simp [hi, hj]

end ConnectomeGain

