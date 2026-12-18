-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.SpectralTools
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Matrix

namespace ConnectomeGain

open Spectral Filter Topology Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Drift

/-- Choose a leading eigenpair on the side of the real axis containing
the reference eigenvalue. The sup norm here only fixes a compact normalization. -/
theorem choose_leader [Nonempty ι] (W : Matrix ι ι ℝ) (lam : ℂ) :
    ∃ (z : ℂ) (v : ι → ℂ), z.re = specAbs W ∧ 0 ≤ z.im * lam.im ∧
      ‖v‖ = 1 ∧ cplx W *ᵥ v = z • v := by
  obtain ⟨z, hz, he⟩ := realizes (cplx W) Complex.re
  obtain ⟨v, hv, heig⟩ := mem_vec.mp hz
  have h (w : ℂ) (hw : w.re = specAbs W) (hi : 0 ≤ w.im * lam.im)
      (x : ι → ℂ) (hx : x ≠ 0) (heq : cplx W *ᵥ x = w • x) :
      ∃ (y : ℂ) (u : ι → ℂ), y.re = specAbs W ∧ 0 ≤ y.im * lam.im ∧
        ‖u‖ = 1 ∧ cplx W *ᵥ u = y • u := by
    refine ⟨w, (‖x‖ : ℂ)⁻¹ • x, hw, hi, norm_smul_inv_norm (𝕜 := ℂ) hx, ?_⟩
    rw [Matrix.mulVec_smul, heq, smul_comm]
  rcases le_total 0 (z.im * lam.im) with hp | hp
  · exact h z he hp v hv heig
  refine h ((starRingEnd ℂ) z) he (by rw [Complex.conj_im, neg_mul]; exact neg_nonneg.mpr hp)
    (fun i => (starRingEnd ℂ) (v i)) ?_ ?_
  · intro hn
    apply hv
    funext i
    have hh := congrFun hn i
    simpa using hh
  · funext i
    simpa [Matrix.mulVec, dotProduct, cplx] using congrArg (starRingEnd ℂ) (congrFun heig i)

theorem prod_bound (R : Multiset ℂ) (z : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x ∈ R, d ≤ ‖z - x‖) : d ^ R.card ≤ ‖(R.map (z - ·)).prod‖ := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons a R ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
      (pow_nonneg hd _) (norm_nonneg _)

/-- Evaluating the perturbed characteristic polynomial at a fixed point
controls how far the whole spectrum can have moved to its left. -/
theorem gap_bound (W : Matrix ι ι ℝ) (z : ℂ) :
    (max (z.re - specAbs W) 0) ^ Fintype.card ι ≤
      ‖(z • (1 : Matrix ι ι ℂ) - cplx W).det‖ := by
  let A := cplx W
  have h := IsAlgClosed.splits A.charpoly
  have hc : A.charpoly.roots.card = Fintype.card ι :=
    h.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim A)
  have he : (z • (1 : Matrix ι ι ℂ) - cplx W).det = A.charpoly.eval z := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [he, h.eval_eq_prod_roots_of_monic A.charpoly_monic, ← hc]
  refine prod_bound _ _ _ (le_max_right _ _) fun w hw => max_le ?_ (norm_nonneg _)
  have hw' : w ∈ spectrum ℂ (cplx W) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hw)
  exact (sub_le_sub_left (re_le hw') _).trans (Complex.re_le_norm (z - w))

theorem simple_span (A : Matrix ι ι ℂ) (z : ℂ) (v y : ι → ℂ)
    (hv : A *ᵥ v = z • v) (hv0 : v ≠ 0) (hy : A *ᵥ y = z • y)
    (hs : rootMultiplicity z A.charpoly = 1) : ∃ c : ℂ, c • v = y := by
  let E := Module.End.eigenspace A.toLin' z
  have hle : Submodule.span ℂ {v} ≤ E :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr hv)
  have hf := LinearMap.finrank_eigenspace_le A.toLin' z
  rw [Matrix.charpoly_toLin', hs] at hf
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hv0]; exact hf)
  apply Submodule.mem_span_singleton.mp
  rw [heq]
  exact Module.End.mem_eigenspace_iff.mpr hy

/-- A compact normalization gives a vector limit along any ultrafilter. -/
theorem compact_point {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (w : ℝ → E) (hw : ∀ t, ‖w t‖ = 1) (l : Ultrafilter ℝ) :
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
theorem leader_limit (A B : Matrix ι ι ℂ) (W : ℝ → Matrix ι ι ℝ)
    (ha : ∀ t, cplx (W t) = A + (t : ℂ) • B) (lam : ℂ)
    (hroot : lam ∈ spectrum ℂ A)
    (hgap : ∀ z ∈ spectrum ℂ A, z ≠ lam → z ≠ (starRingEnd ℂ) lam → z.re < lam.re)
    (z : ℝ → ℂ) (w : ℝ → ι → ℂ)
    (hz : ∀ t, (z t).re = specAbs (W t)) (him : ∀ t, 0 ≤ (z t).im * lam.im)
    (he : ∀ t, cplx (W t) *ᵥ w t = z t • w t)
    (l : Filter ℝ) [l.NeBot] (ht : Tendsto id l (𝓝 0))
    (y : ι → ℂ) (hy : y ≠ 0) (hw : Tendsto w l (𝓝 y)) :
    A *ᵥ y = lam • y := by
  have hm (i : ι) : Tendsto (fun t => (cplx (W t) *ᵥ w t) i) l (𝓝 ((A *ᵥ y) i)) := by
    simp only [ha, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply tendsto_finsetSum
    intro j _
    have h : Tendsto (fun t : ℝ => (t : ℂ)) l (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).comp ht
    exact (show Tendsto (fun t : ℝ => A i j + (t : ℂ) * B i j) l (𝓝 (A i j)) by
      simpa using (h.mul_const (B i j)).const_add (A i j)).mul (tendsto_pi_nhds.mp hw j)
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
    have hcont : Continuous (fun t : ℝ =>
        (lam • (1 : Matrix ι ι ℂ) - (A + (t : ℂ) • B)).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hdt : Tendsto (fun t => ‖(lam • (1 : Matrix ι ι ℂ) - cplx (W t)).det‖)
        l (𝓝 0) := by
      simpa only [ha, Function.comp_def, id, Complex.ofReal_zero, zero_smul, add_zero,
        mem_det.mp hroot, norm_zero] using ((hcont.tendsto 0).comp ht).norm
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

omit [DecidableEq ι] in
/-- Exact left-eigenvector identity for an affine matrix perturbation. -/
theorem slope_eq (A B : Matrix ι ι ℂ) (u x : ι → ℂ) (lam z : ℂ)
    (hu : Aᵀ *ᵥ u = lam • u) (t : ℝ) (ht : t ≠ 0)
    (he : (A + (t : ℂ) • B) *ᵥ x = z • x) (hd : u ⬝ᵥ x ≠ 0) :
    t⁻¹ * (z.re - lam.re) = (u ⬝ᵥ (B *ᵥ x) / (u ⬝ᵥ x)).re := by
  have h := congrArg (fun v => u ⬝ᵥ v) he
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Matrix.dotProduct_mulVec u A, ← Matrix.mulVec_transpose,
    hu, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have eq : (z - lam) / (t : ℂ) = u ⬝ᵥ (B *ᵥ x) / (u ⬝ᵥ x) := by
    apply (div_eq_div_iff (Complex.ofReal_ne_zero.mpr ht) hd).mpr
    rw [sub_mul, mul_comm _ (t : ℂ), ← h, add_sub_cancel_left]
  rw [← eq, Complex.div_ofReal_re, Complex.sub_re, div_eq_mul_inv, mul_comm]

/-- A spectral gap up to conjugation and a simple root suffice for the
directional derivative. Along each ultrafilter, normalize the leading
eigenvectors and take their limit. The arbitrary scale of the limit cancels
between the two pairings in the slope. -/
theorem affine (A B : Matrix ι ι ℂ) (W : ℝ → Matrix ι ι ℝ)
    (ha : ∀ t, cplx (W t) = A + (t : ℂ) • B) (lam : ℂ) (v u : ι → ℂ)
    (hv : A *ᵥ v = lam • v) (hv0 : v ≠ 0) (hu : Aᵀ *ᵥ u = lam • u)
    (huv : u ⬝ᵥ v ≠ 0) (hlead : lam.re = specAbs (W 0))
    (hsimple : rootMultiplicity lam A.charpoly = 1)
    (hgap : ∀ z ∈ spectrum ℂ A, z ≠ lam → z ≠ (starRingEnd ℂ) lam → z.re < lam.re) :
    HasDerivAt (fun t => specAbs (W t)) (u ⬝ᵥ (B *ᵥ v) / (u ⬝ᵥ v)).re 0 := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv0
  let _ : Nonempty ι := ⟨i⟩
  choose z w hz him hw he using fun t => choose_leader (W t) lam
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_ultrafilter]
  intro l hl
  obtain ⟨y, hy, hwy⟩ := compact_point w hw l
  have ht : Tendsto id (l : Filter ℝ) (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hm := leader_limit A B W ha lam (mem_vec.mpr ⟨v, hv0, hv⟩) hgap z w hz him he _ ht y hy hwy
  obtain ⟨c, hc⟩ := simple_span A lam v y hv hv0 hm hsimple
  have hc0 : c ≠ 0 := by intro h; simp [h, hy.symm] at hc
  have hyu : u ⬝ᵥ y ≠ 0 := by
    rw [← hc, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc0 huv
  have ratio : u ⬝ᵥ (B *ᵥ y) / (u ⬝ᵥ y) = u ⬝ᵥ (B *ᵥ v) / (u ⬝ᵥ v) := by
    rw [← hc, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hc0]
  have hd : Tendsto (fun t => u ⬝ᵥ w t) (l : Filter ℝ) (𝓝 (u ⬝ᵥ y)) :=
    tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hwy j).const_mul (u j)
  have hn : Tendsto (fun t => u ⬝ᵥ (B *ᵥ w t)) (l : Filter ℝ) (𝓝 (u ⬝ᵥ (B *ᵥ y))) := by
    simp only [dotProduct, Matrix.mulVec]
    apply tendsto_finsetSum
    intro j _
    exact (tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.mp hwy k).const_mul (B j k)).const_mul _
  have ht0 : ∀ᶠ t in (l : Filter ℝ), t ≠ 0 := hl self_mem_nhdsWithin
  rw [← ratio]
  refine ((Complex.continuous_re.tendsto _).comp (hn.div hd hyu)).congr' ?_
  filter_upwards [ht0, hd.eventually_ne hyu] with t ht' hden
  simp only [Function.comp_apply, Pi.div_apply, zero_add, smul_eq_mul, ← hlead, ← hz t]
  exact (slope_eq A B u (w t) lam (z t) hu t ht' (by rw [← ha, he]) hden).symm

theorem rotate_abscissa (U W : Matrix ι ι ℝ) : specAbs (U * W) = specAbs (W * U) := by
  have hs : spectrum ℂ (cplx (U * W)) = spectrum ℂ (cplx (W * U)) := by
    ext z
    rw [cplx_mul, cplx_mul, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_mul_comm, Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [specAbs, hs, specAbs]

end Drift

theorem thm3_1_alpha_differentiable_proof (W : Matrix ι ι ℝ) (lam1 : ℂ) (v u : ι → ℂ)
    (hv : cplx W *ᵥ v = lam1 • v) (hv0 : v ≠ 0) (hu : (cplx W)ᵀ *ᵥ u = lam1 • u)
    (huv : u ⬝ᵥ v ≠ 0) (hlead : lam1.re = specAbs W)
    (hsimple : rootMultiplicity lam1 (cplx W).charpoly = 1)
    (hgap : ∀ z ∈ spectrum ℂ (cplx W), z ≠ lam1 → z ≠ (starRingEnd ℂ) lam1 → z.re < lam1.re)
    (i : ι) :
    HasDerivAt (fun ε : ℝ => specAbs (diagonal ((1 : ι → ℝ) + ε • Pi.single i 1) * W))
        (lam1 * u i * v i / (u ⬝ᵥ v)).re 0 ∧
      HasDerivAt (fun ε : ℝ => specAbs (W * diagonal ((1 : ι → ℝ) + ε • Pi.single i 1)))
        (lam1 * u i * v i / (u ⬝ᵥ v)).re 0 := by
  let d : ι → ℝ := Pi.single i 1
  let X : ℝ → Matrix ι ι ℝ := fun t => diagonal ((1 : ι → ℝ) + t • d) * W
  let B := cplx (diagonal d * W)
  have hX (t : ℝ) : cplx (X t) = cplx W + (t : ℂ) • B := by
    have hdiag : diagonal ((1 : ι → ℝ) + t • d) = 1 + t • diagonal d := by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add]
      rfl
    unfold X B
    rw [hdiag, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, cplx_add, cplx_smul]
  have h0 : X 0 = W := by simp [X, show diagonal (1 : ι → ℝ) = 1 from Matrix.diagonal_one]
  have hB : u ⬝ᵥ (B *ᵥ v) = lam1 * u i * v i := by
    unfold B
    rw [cplx_mul, cplx_diag, ← Matrix.mulVec_mulVec, hv]
    simp only [dotProduct, diagC, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [d]
      ring
    · intro j _ hj
      simp [d, Pi.single_eq_of_ne hj]
    · simp
  have hd := Drift.affine (cplx W) B X hX lam1 v u hv hv0 hu huv
    (by rw [h0, hlead]) hsimple hgap
  rw [hB] at hd
  refine ⟨hd, hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  exact Drift.rotate_abscissa W _

end ConnectomeGain

