-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.Perron
import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Matrix

namespace ConnectomeGain

open Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Saturation

section Quadratic
omit [DecidableEq ι]

theorem dot_nn (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sym_eval (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [symPart, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose,
    dotProduct_comm x (x ᵥ* A), ← Matrix.dotProduct_mulVec]
  ring

theorem unit_rayleigh (H : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (H *ᵥ x) ≤ rayleighMax H := by
  refine le_csSup ?_ ⟨x, hx, rfl⟩
  refine ⟨∑ i, ∑ j, |H i j|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change y ⬝ᵥ y = 1 at hy
  have hb (i) : |y i| ≤ 1 := by
    have he : y i * y i ≤ 1 := (Finset.single_le_sum (f := fun k => y k * y k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq hy
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hb i)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hb j))

theorem quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ rayleighMax (symPart A) * (x ⬝ᵥ x) := by
  by_cases hz : x = 0
  · simp [hz]
  have hp : 0 < x ⬝ᵥ x := (dot_nn x).lt_of_ne fun h => hz (dotProduct_self_eq_zero.mp h.symm)
  let a := (Real.sqrt (x ⬝ᵥ x))⁻¹
  have ha : a * a = (x ⬝ᵥ x)⁻¹ := by
    unfold a
    rw [← mul_inv, Real.mul_self_sqrt hp.le]
  have h1 : (a • x) ⬝ᵥ (a • x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ha, inv_mul_cancel₀ hp.ne']
  have h := unit_rayleigh (symPart A) _ h1
  rw [sym_eval, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ha, mul_comm, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ hp).mp h

/-- On the support of a complex vector the eigenvalue equation suffices.
The terms from the real and imaginary parts cancel each other. -/
theorem on_support (A : Matrix ι ι ℝ) (v : ι → ℂ) (z : ℂ) (hv : v ≠ 0)
    (he : ∀ i, v i ≠ 0 → (cplx A *ᵥ v) i = z * v i) :
    z.re ≤ rayleighMax (symPart A) := by
  let x := fun i => (v i).re
  let y := fun i => (v i).im
  have hp : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    by_contra! hn
    have hx : x = 0 := dotProduct_self_eq_zero.mp (by linarith [dot_nn x, dot_nn y])
    have hy : y = 0 := dotProduct_self_eq_zero.mp (by linarith [dot_nn x, dot_nn y])
    exact hv (funext fun i => Complex.ext (congrFun hx i) (congrFun hy i))
  apply le_of_mul_le_mul_right _ hp
  have hsum : z.re * (x ⬝ᵥ x + y ⬝ᵥ y) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [x, y, hi]
    have hx : (A *ᵥ x) i = z.re * x i - z.im * y i := by
      simpa [Matrix.mulVec, dotProduct, cplx, x, y, Complex.mul_re] using
        congrArg Complex.re (he i hi)
    have hy : (A *ᵥ y) i = z.re * y i + z.im * x i := by
      simpa [Matrix.mulVec, dotProduct, cplx, x, y, Complex.mul_im] using
        congrArg Complex.im (he i hi)
    rw [hx, hy]
    ring
  rw [hsum, mul_add]
  exact add_le_add (quadratic A x) (quadratic A y)

end Quadratic

/-- Extend a subsystem vector to the whole network by zeros. -/
noncomputable def pad (S : Finset ι) (v : S → ℂ) (i : ι) : ℂ :=
  if hi : i ∈ S then v ⟨i, hi⟩ else 0

omit [Fintype ι] in
theorem pad_nonzero {S : Finset ι} {v : S → ℂ} (hv : v ≠ 0) : pad S v ≠ 0 := by
  intro h
  apply hv
  funext i
  simpa [pad, i.property] using congrFun h i.val

theorem restrict_pad (W : Matrix ι ι ℝ) (S : Finset ι) (v : S → ℂ) (i : S) :
    (cplx W *ᵥ pad S v) i = (cplx (subMat W S) *ᵥ v) i := by
  let f := fun j => (cplx W) i j * pad S v j
  have h0 (j) (_ : j ∈ Finset.univ) (hj : j ∉ S) : f j = 0 := by simp [f, pad, hj]
  change ∑ j, f j = _
  rw [← Finset.sum_subset (Finset.subset_univ S) h0, Finset.sum_subtype S (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro j _
  simp [f, pad, j.property, cplx, subMat]

theorem bound_block (W : Matrix ι ι ℝ) (S : Finset ι) (hS : S.Nonempty)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : specAbs (subMat W S) ≤ muHat d W := by
  let _ : Nonempty S := hS.to_subtype
  obtain ⟨z, hz, hzre⟩ := realizes (cplx (subMat W S)) Complex.re
  obtain ⟨v, hv, he⟩ := mem_vec.mp hz
  let w := fun i => (d i : ℂ) * pad S v i
  have hn (i) : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hw : w ≠ 0 := by
    intro h
    exact pad_nonzero hv (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left (hn i))
  unfold specAbs muHat
  rw [← hzre]
  apply on_support _ w z hw
  intro i hi
  have hmem : i ∈ S := by
    by_contra hn'
    simp [w, pad, hn'] at hi
  have heq : (cplx (scaled d W) *ᵥ w) i = (d i : ℂ) * (cplx W *ᵥ pad S v) i := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [cplx, Matrix.map_apply, scaled, scaledRect, Complex.ofReal_div,
      Complex.ofReal_mul, w]
    field_simp [hn j]
  rw [heq, restrict_pad W S v ⟨i, hmem⟩, he, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp [w, pad, hmem]

theorem finite_blocks (W : Matrix ι ι ℝ) :
    {r | ∃ S : Finset ι, S.Nonempty ∧ r = specAbs (subMat W S)}.Finite := by
  refine (Set.finite_range (fun S : Finset ι => specAbs (subMat W S))).subset ?_
  rintro _ ⟨S, _, rfl⟩
  exact ⟨S, rfl⟩

theorem maximum [Nonempty ι] (W : Matrix ι ι ℝ) :
    ∃ S : Finset ι, S.Nonempty ∧ specAbs (subMat W S) = hFloor W := by
  have hn : {r | ∃ S : Finset ι, S.Nonempty ∧ r = specAbs (subMat W S)}.Nonempty :=
    ⟨_, Finset.univ, Finset.univ_nonempty, rfl⟩
  obtain ⟨S, hs, he⟩ := hn.csSup_mem (finite_blocks W)
  exact ⟨S, hs, he.symm⟩

theorem sub_le (W : Matrix ι ι ℝ) (S : Finset ι) (hs : S.Nonempty) :
    specAbs (subMat W S) ≤ hFloor W :=
  le_csSup (finite_blocks W).bddAbove ⟨S, hs, rfl⟩

theorem full_le [Nonempty ι] (W : Matrix ι ι ℝ) : specAbs W ≤ hFloor W := by
  let e : (Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  have hh : spectrum ℂ (cplx (subMat W Finset.univ)) = spectrum ℂ (cplx W) := by
    ext z
    have he : (cplx (subMat W Finset.univ)).charpoly = (cplx W).charpoly :=
      Matrix.charpoly_reindex e.symm (cplx W)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, he, Matrix.mem_spectrum_iff_isRoot_charpoly]
  have h := sub_le W _ Finset.univ_nonempty
  rwa [specAbs, hh] at h

end Saturation

open Saturation

theorem thm1_6_floor_proof [Nonempty ι] (W : Matrix ι ι ℝ) (E Inh : Finset ι)
    (hE : ∀ i ∈ E, ∀ j ∈ E, 0 ≤ W i j) (U : ℝ) (hU : muDiag W ≤ U) :
    floorF W E Inh ≤ hFloor W ∧ hFloor W ≤ muDiag W ∧ muDiag W ≤ U := by
  refine ⟨?_, ?_, hU⟩
  · apply csSup_le
    · exact ⟨specAbs W, Or.inl (Or.inl rfl)⟩
    rintro x ((hx | ⟨h, rfl⟩) | ⟨h, rfl⟩)
    · exact (show x = specAbs W from hx).le.trans (full_le W)
    · let _ : Nonempty E := h.to_subtype
      have he := perron (subMat W E) (fun i j => hE i i.property j j.property)
      exact (re_le he).trans (sub_le W E h)
    · exact sub_le W Inh h
  · obtain ⟨S, hs, he⟩ := maximum W
    refine le_csInf ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact he.ge.trans (bound_block W S hs d hd)

/-- Rotating the factors lets the zero-padded subsystem mode witness
an eigenvalue even when that eigenvalue is zero. -/
theorem thm1_6_witness_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hg : 0 < g) (S : Finset ι)
    (hS : S.Nonempty) (hmax : specAbs (subMat W S) = hFloor W) :
    SlopeBounded g (fun i s => if i ∈ S then g * s else 0) ∧
      ∃ z ∈ spectrum ℂ (cplx (-1 + W * diagonal (fun i => if i ∈ S then g else 0))),
        z.re = -1 + g * hFloor W := by
  let _ : Nonempty S := hS.to_subtype
  constructor
  · intro i a b hab
    by_cases h : i ∈ S
    · simp only [ite_eq_left h, ← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab)]
      exact ⟨hg.le, le_rfl⟩
    · simp [h, hg.le]
  obtain ⟨z, hz, hzre⟩ := realizes (cplx (subMat W S)) Complex.re
  change z.re = specAbs (subMat W S) at hzre
  obtain ⟨v, hv, he⟩ := mem_vec.mp hz
  let a := fun i => if i ∈ S then g else 0
  have hrot : (g : ℂ) * z ∈ spectrum ℂ (diagC a * cplx W) := by
    refine mem_vec.mpr ⟨pad S v, pad_nonzero hv, ?_⟩
    funext i
    rw [← Matrix.mulVec_mulVec, diagC, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ S
    · rw [restrict_pad W S v ⟨i, hi⟩, he]
      simp [a, pad, hi, mul_assoc]
    · simp [a, pad, hi]
  have hfull : (g : ℂ) * z ∈ spectrum ℂ (cplx W * diagC a) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_mul_comm,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hrot
  refine ⟨-1 + (g : ℂ) * z, ?_, by simp [hzre, hmax]⟩
  rw [cplx_add, cplx_neg_one, cplx_mul, cplx_diag, mem_det]
  rw [mem_det] at hfull
  rw [add_smul, neg_smul, one_smul, add_sub_add_left_eq_sub]
  exact hfull

namespace Saturation

/-- Real projection of a (possibly rotated) complex exponential eigenmode. -/
theorem real_mode (W : Matrix ι ι ℝ) (a : ι → ℝ) (z : ℂ) (v : ι → ℂ)
    (he : cplx (-1 + W * diagonal a) *ᵥ v = z • v) :
    IsSolution (fun _ => 1) W (fun i s => a i * s) (fun _ => 0)
      (fun t i => (Complex.exp (z * t) * v i).re) := by
  let x := fun (t : ℝ) (i : ι) => (Complex.exp (z * t) * v i).re
  let A := -1 + W * diagonal a
  have hx (t : ℝ) : HasDerivAt x (field (fun _ => 1) W (fun i s => a i * s) 0 (x t)) t := by
    rw [hasDerivAt_pi]
    intro i
    have h := ((((hasDerivAt_id' (t : ℂ)).const_mul z).cexp).mul_const (v i)).real_of_complex
    have heq : (cplx A *ᵥ (Complex.exp (z * t) • v)) i =
        Complex.exp (z * t) * z * v i := by
      rw [Matrix.mulVec_smul, he, smul_smul]
      rfl
    have hre : (A *ᵥ x t) i = (Complex.exp (z * t) * z * v i).re := by
      simpa [Matrix.mulVec, dotProduct, cplx, x, Complex.mul_re] using congrArg Complex.re heq
    have hfield : field (fun _ => 1) W (fun i s => a i * s) 0 (x t) = A *ᵥ x t := by
      have ha : applyAct (fun i s => a i * s) (x t) = diagonal a *ᵥ x t :=
        funext fun i => (Matrix.mulVec_diagonal a _ i).symm
      unfold A
      rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      funext j
      simp [field, ha]
    rw [hfield, hre]
    simpa only [mul_one] using h
  exact ⟨(continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt).continuousOn,
    fun t _ => (hx t).hasDerivWithinAt⟩

/-- A single complex mode with nonnegative growth rate rules out attraction
of all real solutions to the same point. The real and imaginary projections
cannot both converge to zero. -/
theorem obstruction (W : Matrix ι ι ℝ) (a : ι → ℝ) (z : ℂ)
    (hz : z ∈ spectrum ℂ (cplx (-1 + W * diagonal a))) (hp : 0 ≤ z.re) :
    ¬ ∃ xs : ι → ℝ, ∀ x : ℝ → ι → ℝ,
      IsSolution (fun _ => 1) W (fun i s => a i * s) (fun _ => 0) x →
        Filter.Tendsto x Filter.atTop (nhds xs) := by
  rintro ⟨xs, hn⟩
  obtain ⟨v, hv, he⟩ := mem_vec.mp hz
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hzero : Filter.Tendsto (fun _ : ℝ => (0 : ι → ℝ)) Filter.atTop (nhds xs) := by
    simpa only [Pi.zero_apply, mul_zero, Complex.zero_re] using! hn _ (real_mode W a z 0 (by simp))
  have hs : xs = 0 := tendsto_nhds_unique hzero tendsto_const_nhds
  subst xs
  let f := fun t : ℝ => Complex.exp (z * t) * v i
  have hr : Filter.Tendsto (fun t => (f t).re) Filter.atTop (nhds 0) :=
    tendsto_pi_nhds.mp (hn _ (real_mode W a z v he)) i
  have him : Filter.Tendsto (fun t => (f t).im) Filter.atTop (nhds 0) := by
    have hi' := tendsto_pi_nhds.mp (hn _ (real_mode W a z ((-Complex.I) • v) (by
      rw [Matrix.mulVec_smul, he, smul_comm]))) i
    simpa [f, add_comm] using hi'
  have hf : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
    simpa [Function.comp_def] using h
  have hb : ‖v i‖ ≤ ‖(0 : ℂ)‖ := by
    apply ge_of_tendsto hf.norm
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    unfold f
    rw [norm_mul, Complex.norm_exp]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by
      simpa using mul_nonneg hp ht))
  exact (norm_pos_iff.mpr hi).not_ge (by simpa using hb)

end Saturation

open Filter Topology

theorem thm1_6_no_gas_proof [Nonempty ι] (W : Matrix ι ι ℝ) (g : ℝ) (hH : 0 < hFloor W)
    (hg : 1 / hFloor W ≤ g) :
    ∃ φ : ι → ℝ → ℝ, SlopeBounded g φ ∧
      ¬ ∃ xs : ι → ℝ, ∀ x : ℝ → ι → ℝ, IsSolution (fun _ => 1) W φ (fun _ => 0) x →
        Tendsto x atTop (𝓝 xs) := by
  obtain ⟨S, hs, he⟩ := maximum W
  have hg' := (one_div_pos.mpr hH).trans_le hg
  obtain ⟨hφ, z, hz, hzr⟩ := thm1_6_witness_proof W g hg' S hs he
  let a := fun i => if i ∈ S then g else 0
  refine ⟨fun i s => a i * s, ?_, obstruction W a z hz ?_⟩
  · simpa [a, ite_mul] using hφ
  · rw [hzr]
    linarith [(div_le_iff₀ hH).mp hg]

end ConnectomeGain

