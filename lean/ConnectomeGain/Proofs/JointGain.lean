-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.Abscissa
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Matrix

namespace ConnectomeGain

open Spectral Filter Topology Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Joint

open Drift

/-- A compact normalization gives a vector limit along any ultrafilter. -/
theorem compact_point {J E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (w : J → E) (hw : ∀ t, ‖w t‖ = 1) (l : Ultrafilter J) :
    ∃ y : E, y ≠ 0 ∧ Tendsto w l (𝓝 y) := by
  have hm : Metric.sphere (0 : E) 1 ∈ Ultrafilter.map w l := by
    rw [Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall fun t => by
      simpa [Metric.mem_sphere] using hw t
  obtain ⟨y, hy, ht⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ht
  exact ⟨y, fun he => by simp [he] at hy, ht⟩

/-- Limits of leading pairs on a chosen side of the real axis must belong
to the reference eigenspace. The eigenvalues converge by taking a quotient
at a nonzero component of the limiting vector. -/
theorem top_limit (A : Matrix ι ι ℂ) (W : (ι → ℝ) → Matrix ι ι ℝ)
    (ha : Continuous (fun t => cplx (W t))) (h0 : cplx (W 0) = A) (lam : ℂ)
    (hroot : lam ∈ spectrum ℂ A)
    (hgap : ∀ z ∈ spectrum ℂ A, z ≠ lam → z ≠ (starRingEnd ℂ) lam → z.re < lam.re)
    (z : (ι → ℝ) → ℂ) (w : (ι → ℝ) → ι → ℂ)
    (hz : ∀ t, (z t).re = specAbs (W t)) (him : ∀ t, 0 ≤ (z t).im * lam.im)
    (he : ∀ t, cplx (W t) *ᵥ w t = z t • w t)
    (l : Filter (ι → ℝ)) [l.NeBot] (ht : Tendsto id l (𝓝 0))
    (y : ι → ℂ) (hy : y ≠ 0) (hw : Tendsto w l (𝓝 y)) :
    A *ᵥ y = lam • y := by
  have hm (i : ι) : Tendsto (fun t => (cplx (W t) *ᵥ w t) i) l (𝓝 ((A *ᵥ y) i)) := by
    simp only [Matrix.mulVec, dotProduct]
    apply tendsto_finsetSum
    intro j _
    have h : Tendsto (fun t => cplx (W t) i j) l (𝓝 (A i j)) := by
      simpa only [h0, Function.comp_def, id] using ((ha.matrix_elem i j).tendsto 0).comp ht
    exact h.mul (tendsto_pi_nhds.mp hw j)
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  let μ := (A *ᵥ y) i / y i
  have hwi := tendsto_pi_nhds.mp hw i
  have hzlim : Tendsto z l (𝓝 μ) := by
    refine ((hm i).div hwi hi).congr' ?_
    filter_upwards [hwi.eventually_ne hi] with t ht'
    simp only [Pi.div_apply, he, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ ht']
  have hμ : A *ᵥ y = μ • y := by
    funext j
    exact tendsto_nhds_unique_of_eventuallyEq (hm j) (hzlim.mul (tendsto_pi_nhds.mp hw j))
      (Eventually.of_forall fun t => congrFun (he t) j)
  have hμspec : μ ∈ spectrum ℂ A := mem_vec.mpr ⟨y, hy, hμ⟩
  have hnot : ¬ μ.re < lam.re := by
    intro hlt
    have hcont : Continuous (fun t => (lam • (1 : Matrix ι ι ℂ) - cplx (W t)).det) :=
      (continuous_const.sub ha).matrix_det
    have hdt : Tendsto (fun t => ‖(lam • (1 : Matrix ι ι ℂ) - cplx (W t)).det‖)
        l (𝓝 0) := by
      simpa only [h0, Function.comp_def, id, mem_det.mp hroot, norm_zero] using
        ((hcont.tendsto 0).comp ht).norm
    have hzt : Tendsto (fun t => specAbs (W t)) l (𝓝 μ.re) := by
      simpa only [Function.comp_def, hz] using (Complex.continuous_re.tendsto μ).comp hzlim
    have hg := le_of_tendsto_of_tendsto
      (((hzt.const_sub lam.re).max (tendsto_const_nhds (x := (0 : ℝ)))).pow (Fintype.card ι))
      hdt (Eventually.of_forall fun t => gap_bound (W t) lam)
    exact (pow_pos (lt_max_of_lt_left (sub_pos.mpr hlt)) _).not_ge hg
  have heq : μ = lam := by
    by_contra hne
    have hconj : μ = (starRingEnd ℂ) lam := by_contra fun h => hnot (hgap μ hμspec hne h)
    have hh := ge_of_tendsto (((Complex.continuous_im.tendsto μ).comp hzlim).mul_const lam.im)
      (Eventually.of_forall him)
    rw [hconj, Complex.conj_im] at hh
    exact hne (hconj.trans (Complex.conj_eq_iff_im.mpr (by nlinarith)))
  rwa [heq] at hμ


/-- The coefficient map contracts gain deviations against the current right
vector, divided by its pairing with the fixed left vector. -/
noncomputable def coeff (A : Matrix ι ι ℂ) (u y : ι → ℂ) : (ι → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight
    (u i * (A *ᵥ y) i / (u ⬝ᵥ y))

omit [DecidableEq ι] in
theorem coeff_apply (A : Matrix ι ι ℂ) (u y : ι → ℂ) (δ : ι → ℝ) :
    coeff A u y δ = ∑ i, (δ i : ℂ) * (u i * (A *ᵥ y) i / (u ⬝ᵥ y)) := by
  simp only [coeff, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul]

omit [DecidableEq ι] in
theorem coeff_smul (A : Matrix ι ι ℂ) (u v : ι → ℂ) (c : ℂ) (hc : c ≠ 0) :
    coeff A u (c • v) = coeff A u v := by
  simp only [coeff, Matrix.mulVec_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
    mul_left_comm (u _) c, mul_div_mul_left _ _ hc]

omit [DecidableEq ι] in
theorem coeff_cont (A : Matrix ι ι ℂ) (u y : ι → ℂ) (h : u ⬝ᵥ y ≠ 0) :
    ContinuousAt (coeff A u) y := by
  unfold coeff
  apply tendsto_finsetSum
  intro i _
  have hnum : Continuous (fun v => u i * (A *ᵥ v) i) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hden : Continuous (fun v => u ⬝ᵥ v) := by unfold dotProduct; fun_prop
  exact ((ContinuousLinearMap.smulRightL ℝ (ι → ℝ) ℂ (ContinuousLinearMap.proj i)).continuous.tendsto _).comp ((hnum.tendsto y).div (hden.tendsto y) h)

theorem perturb (W : Matrix ι ι ℝ) (δ : ι → ℝ) (u y : ι → ℂ) (lam z : ℂ)
    (hu : (cplx W)ᵀ *ᵥ u = lam • u)
    (he : cplx (diagonal (1 + δ) * W) *ᵥ y = z • y) (hd : u ⬝ᵥ y ≠ 0) :
    z - lam = coeff (cplx W) u y δ := by
  have hv : diagonal (1 + δ) = 1 + diagonal δ := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
    rfl
  rw [hv, Matrix.add_mul, Matrix.one_mul, cplx_add, cplx_mul, cplx_diag, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec] at he
  have h := congrArg (fun v => u ⬝ᵥ v) he
  rw [dotProduct_add, dotProduct_smul, Matrix.dotProduct_mulVec u (cplx W),
    ← Matrix.mulVec_transpose, hu, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  rw [coeff_apply]
  have hsum :
      (∑ i, (δ i : ℂ) * (u i * (cplx W *ᵥ y) i / (u ⬝ᵥ y))) =
      (u ⬝ᵥ (diagC δ *ᵥ (cplx W *ᵥ y))) / (u ⬝ᵥ y) := by
    conv_rhs => rw [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagC, Matrix.mulVec_diagonal]
    ring
  rw [hsum, eq_div_iff hd, sub_mul, ← h, add_sub_cancel_left]

end Joint

/-- Joint differentiability in all gain coordinates. The exact difference
uses the current right eigenvector. Its coefficient map converges in operator
norm, because every limiting right vector is proportional to the given one. -/
theorem thm3_1_alpha_frechet_proof (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
    (hv : cplx W *ᵥ v = lam1 • v) (hv0 : v ≠ 0) (hu : (cplx W)ᵀ *ᵥ u = lam1 • u)
    (huv : u ⬝ᵥ v ≠ 0) (hlead : lam1.re = specAbs W)
    (hsimple : rootMultiplicity lam1 (cplx W).charpoly = 1)
    (hgap : ∀ z ∈ spectrum ℂ (cplx W), z ≠ lam1 → z ≠ (starRingEnd ℂ) lam1 → z.re < lam1.re) :
    HasFDerivAt (fun δ : ι → ℝ => specAbs (diagonal ((1 : ι → ℝ) + δ) * W))
        (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
        0 ∧
      HasFDerivAt (fun δ : ι → ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + δ)))
        (∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
        0 := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv0
  let _ : Nonempty ι := ⟨i⟩
  let X := fun δ : ι → ℝ => diagonal (1 + δ) * W
  have hX : X 0 = W := by
    simp only [X, add_zero, show diagonal (1 : ι → ℝ) = 1 from Matrix.diagonal_one, Matrix.one_mul]
  have hc : Continuous (fun δ => cplx (X δ)) := by
    apply continuous_matrix
    intro j k
    simp only [X, cplx, Matrix.map_apply, Matrix.diagonal_mul, Pi.add_apply]
    fun_prop
  let L := Joint.coeff (cplx W) u v
  let D := ∑ i, (lam1 * u i * v i / (u ⬝ᵥ v)).re •
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have hD (δ : ι → ℝ) : D δ = (L δ).re := by
    simp only [D, L, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Joint.coeff_apply, Complex.re_sum, hv, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm (u j), ← mul_assoc lam1, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  choose z w hz him hw he using fun δ => Drift.choose_leader (X δ) lam1
  have hd : HasFDerivAt (fun δ => specAbs (X δ)) D 0 := by
    rw [hasFDerivAt_iff_tendsto, tendsto_iff_ultrafilter]
    intro l hl
    obtain ⟨y, hy, ht⟩ := Joint.compact_point w hw l
    have hlim := Joint.top_limit (cplx W) X hc (by rw [hX]) lam1
      (mem_vec.mpr ⟨v, hv0, hv⟩) hgap z w hz him he _ (tendsto_id.mono_left hl) y hy ht
    obtain ⟨c, hc⟩ := Drift.simple_span (cplx W) lam1 v y hv hv0 hlim hsimple
    have hc0 : c ≠ 0 := fun h => hy (by rw [← hc, h, zero_smul])
    have hyu : u ⬝ᵥ y ≠ 0 := by
      rw [← hc, dotProduct_smul, smul_eq_mul]
      exact mul_ne_zero hc0 huv
    have hden : Tendsto (fun δ => u ⬝ᵥ w δ) (l : Filter (ι → ℝ)) (𝓝 (u ⬝ᵥ y)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp ht j).const_mul (u j)
    have hcoeff : Tendsto (fun δ => Joint.coeff (cplx W) u (w δ))
        (l : Filter (ι → ℝ)) (𝓝 L) := by
      have e : Joint.coeff (cplx W) u y = L := by rw [← hc, Joint.coeff_smul _ _ _ _ hc0]
      rw [← e]
      exact (Joint.coeff_cont (cplx W) u y hyu).tendsto.comp ht
    have hl0 : Tendsto (fun δ => ‖Joint.coeff (cplx W) u (w δ) - L‖)
        (l : Filter (ι → ℝ)) (𝓝 0) := by simpa using (hcoeff.sub_const L).norm
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hl0
    filter_upwards [hden.eventually_ne hyu] with δ hnd
    let B := Joint.coeff (cplx W) u (w δ) - L
    have eq : specAbs (X δ) - specAbs (X 0) - D δ = (B δ).re := by
      rw [← hz δ, hX, ← hlead, hD, ← Complex.sub_re, ← Complex.sub_re,
        Joint.perturb W δ u (w δ) lam1 (z δ) hu (he δ) hnd]
      rfl
    rw [sub_zero, eq, mul_comm, ← div_eq_mul_inv, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm (B δ)) (norm_nonneg δ)).trans
      (B.ratio_le_opNorm δ)
  refine ⟨hd, hd.congr_of_eventuallyEq (Eventually.of_forall fun δ => ?_)⟩
  exact Drift.rotate_abscissa W _

end ConnectomeGain

