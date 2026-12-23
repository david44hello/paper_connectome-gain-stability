-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Proofs.Sensitivity
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

open Matrix

namespace ConnectomeGain

open Sensitivity Filter Topology

namespace ActiveSet

/-- Carathéodory reduces the hull to finitely many compact parameter spaces. -/
theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hs : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  let weights (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hw (n : ℕ) : IsCompact (weights n) := by
    have hclosed : IsClosed (weights n) := by
      change IsClosed ({w : Fin n → ℝ | ∀ i, 0 ≤ w i} ∩ {w : Fin n → ℝ | ∑ i, w i = 1})
      apply IsClosed.inter
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (by fun_prop) continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := (1 : Fin n → ℝ))) hclosed ?_
    intro w h
    exact ⟨h.1, fun i => (Finset.single_le_sum (f := w) (fun j _ => h.1 j)
      (Finset.mem_univ i)).trans_eq h.2⟩
  let f (n : ℕ) (p : (weights n) × (Fin n → S)) := ∑ i, p.1.val i • (p.2 i : E)
  have hc (n) : IsCompact (Set.range (f n)) := by
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
    let _ : CompactSpace (weights n) := isCompact_iff_compactSpace.mp (hw n)
    apply isCompact_range
    unfold f
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let N := Module.finrank ℝ E + 1
  have eq : convexHull ℝ S = ⋃ n ∈ Set.Iic N, Set.range (f n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_Iic]
    constructor
    · intro hx
      obtain ⟨J, inst, z, w, hz, ha, hp, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin J).symm
      have hm : w ∘ e ∈ weights (Fintype.card J) :=
        ⟨fun i => (hp (e i)).le, (e.sum_comp w).trans hsum⟩
      have hn : Fintype.card J ≤ N := ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨Fintype.card J, hn, (⟨_, hm⟩, fun i => ⟨z (e i), hz ⟨e i, rfl⟩⟩), ?_⟩
      exact (e.sum_comp (fun j => w j • z j)).trans he
    · rintro ⟨n, _, ⟨w, z⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w.val (fun j => (z j : E))
        w.property.1 w.property.2 (fun j => (z j).property) rfl
  rw [eq]
  exact (Set.finite_Iic N).isCompact_biUnion fun n _ => hc n

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem represent (f : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ w : ι → ℝ, ∀ y, f y = y ⬝ᵥ w := by
  refine ⟨fun i => f (Pi.single i 1), fun y => ?_⟩
  have he : ∑ i, y i • (Pi.single i 1 : ι → ℝ) = y := by
    funext j
    rw [Finset.sum_apply]
    simp only [← Pi.single_smul', smul_eq_mul, mul_one]
    simp
  calc
    f y = f (∑ i, y i • (Pi.single i 1 : ι → ℝ)) := congrArg f he.symm
    _ = _ := by simp [map_sum, dotProduct]

theorem unit_compact : IsCompact {v : ι → ℝ | v ⬝ᵥ v = 1} := by
  have hclosed : IsClosed {v : ι → ℝ | v ⬝ᵥ v = 1} :=
    isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -1) (b := (1 : ι → ℝ))) hclosed ?_
  intro v hv
  exact ⟨fun i => (abs_le.mp (abs_le_one_of_unit hv i)).1,
    fun i => (abs_le.mp (abs_le_one_of_unit hv i)).2⟩

theorem unit_nonempty [Nonempty ι] : {v : ι → ℝ | v ⬝ᵥ v = 1}.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, by simp [dotProduct, Pi.single_apply]⟩

noncomputable def value (W : Matrix ι ι ℝ) (x : ι → ℝ) :=
  muHat (fun i => Real.exp (x i)) W

noncomputable def grad (W : Matrix ι ι ℝ) (x v : ι → ℝ) : ι → ℝ :=
  let A := scaled (fun i => Real.exp (x i)) W
  fun i => v i * ((A *ᵥ v) i - (Aᵀ *ᵥ v) i)

omit [DecidableEq ι] in
theorem continuous_form (W : Matrix ι ι ℝ) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => testFn W p.1 p.2) := by
  simp only [testFn, Matrix.mulVec, dotProduct, scaled, scaledRect]
  fun_prop (disch := exact fun _ => Real.exp_ne_zero _)

theorem maximum [Nonempty ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ testFn W v x = value W x := by
  have hc : Continuous (fun v : ι → ℝ => testFn W v x) :=
    (continuous_form W).comp (continuous_id.prodMk continuous_const)
  obtain ⟨v, hv, hm⟩ := unit_compact.exists_isMaxOn unit_nonempty hc.continuousOn
  refine ⟨v, hv, (testFn_le W _ hv x).antisymm ?_⟩
  apply csSup_le
  · exact ⟨_, v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  simp only [quad_symPart]
  exact hm hw

theorem active_iff (W : Matrix ι ι ℝ) (x v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    testFn W v x = value W x ↔
      symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v = value W x • v := by
  let A := scaled (fun i => Real.exp (x i)) W
  let H := symPart A
  let P := value W x • (1 : Matrix ι ι ℝ) - H
  have hq (y) : star y ⬝ᵥ (P *ᵥ y) = value W x * (y ⬝ᵥ y) - testFn W y x := by
    unfold P H
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, quad_symPart]
    rfl
  have hp : P.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_) ?_
    · unfold Matrix.IsSymm P H symPart
      rw [transpose_sub, transpose_smul, transpose_one, transpose_smul,
        transpose_add, transpose_transpose, add_comm Aᵀ]
    · intro y
      rw [hq, sub_nonneg]
      exact quad_le_rayleigh A y
  have eq := hp.dotProduct_mulVec_zero_iff (x := v)
  rw [hq, hv, mul_one, sub_eq_zero, show P = value W x • (1 : Matrix ι ι ℝ) - H from rfl,
    sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm, eq_comm (a := value W x • v)] at eq
  exact eq

noncomputable def active (W : Matrix ι ι ℝ) (x : ι → ℝ) :=
  {v : ι → ℝ | v ⬝ᵥ v = 1 ∧ testFn W v x = value W x}

theorem compact_grad (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsCompact (grad W x '' active W x) := by
  have hs : IsCompact (active W x) :=
    unit_compact.inter_right (isClosed_eq
      (show Continuous (fun v => testFn W v x) from
        (continuous_form W).comp (continuous_id.prodMk continuous_const)) continuous_const)
  apply hs.image
  unfold grad
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem exp_slope (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * a) - 1) / t) (𝓝[>] 0) (𝓝 a) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
    simpa using (hasDerivAt_mul_const (x := (0 : ℝ)) a).exp
  simpa only [zero_add, zero_mul, mul_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using h.tendsto_slope_zero_right

theorem slope_sum (W : Matrix ι ι ℝ) (v x w : ι → ℝ) (t : ℝ) :
    (testFn W v (x + t • w) - testFn W v x) / t =
      ∑ k, ∑ j, v k * v j * W k j * (Real.exp (x k - x j) *
        ((Real.exp (t * (w k - w j)) - 1) / t)) := by
  have h0 := testFn_line W v x w 0
  simp only [zero_smul, add_zero, zero_mul] at h0
  rw [testFn_line, h0, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.exp_add]
  ring

theorem slope_limit {J : Type*} (W : Matrix ι ι ℝ) (x w v : ι → ℝ)
    {l : Filter J} (X V : J → ι → ℝ) (T : J → ℝ)
    (hx : Tendsto X l (𝓝 x)) (hv : Tendsto V l (𝓝 v)) (ht : Tendsto T l (𝓝[>] 0)) :
    Tendsto (fun p => (testFn W (V p) (X p + T p • w) - testFn W (V p) (X p)) / T p)
      l (𝓝 (grad W x v ⬝ᵥ w)) := by
  unfold grad
  simp only [slope_sum, ← testFn_grad]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (((tendsto_pi_nhds.mp hv i).mul (tendsto_pi_nhds.mp hv j)).mul_const (W i j)).mul
    (((tendsto_pi_nhds.mp hx i).sub (tendsto_pi_nhds.mp hx j)).rexp.mul
      ((exp_slope (w i - w j)).comp ht))

/-- At the perturbed endpoint use a maximizing vector. Every limit of such
vectors maximizes at the reference point by comparison with a fixed maximizer. -/
theorem active_limit [Nonempty ι] {J : Type*} (W : Matrix ι ι ℝ) (x v : ι → ℝ)
    {l : Filter J} [l.NeBot] (X V : J → ι → ℝ)
    (hx : Tendsto X l (𝓝 x)) (hv : Tendsto V l (𝓝 v))
    (hV : ∀ p, V p ∈ active W (X p)) : v ∈ active W x := by
  have hu : v ⬝ᵥ v = 1 := unit_compact.isClosed.mem_of_tendsto hv
    (Eventually.of_forall fun p => (hV p).1)
  obtain ⟨u, hu', he⟩ := maximum W x
  refine ⟨hu, (testFn_le W v hu x).antisymm ?_⟩
  change value W x ≤ _
  rw [← he]
  have hc := continuous_form W
  exact le_of_tendsto_of_tendsto
    ((hc.tendsto (u, x)).comp (tendsto_const_nhds.prodMk_nhds hx))
    ((hc.tendsto (v, x)).comp (hv.prodMk_nhds hx))
    (Eventually.of_forall fun p => (testFn_le W u hu' (X p)).trans_eq (hV p).2.symm)

/-- Any strict upper bound on all active directional slopes bounds
Clarke's generalized directional derivative. -/
theorem upper [Nonempty ι] (W : Matrix ι ι ℝ) (x w : ι → ℝ) (b : ℝ)
    (h : ∀ v ∈ active W x, grad W x v ⬝ᵥ w < b) :
    clarkeDirDeriv (value W) x w ≤ (b : EReal) := by
  let X := fun p : (ι → ℝ) × ℝ => p.1 + p.2 • w
  choose V hunit hmax using fun p => maximum W (X p)
  refine limsup_le_of_le (h := ?_)
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  have hmem : {v : ι → ℝ | v ⬝ᵥ v = 1} ∈ Ultrafilter.map V l :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall hunit)
  obtain ⟨v, _, hv⟩ := unit_compact.ultrafilter_le_nhds' _ hmem
  rw [Ultrafilter.coe_map] at hv
  have hx : Tendsto Prod.fst (l : Filter ((ι → ℝ) × ℝ)) (𝓝 x) := tendsto_fst.mono_left hl
  have ht : Tendsto Prod.snd (l : Filter ((ι → ℝ) × ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_snd.mono_left hl
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  have hX : Tendsto X (l : Filter ((ι → ℝ) × ℝ)) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hx.add (ht0.smul_const w)
  have ha := active_limit W x v X V hX hv (fun p => ⟨hunit p, hmax p⟩)
  have hs := slope_limit W x w v Prod.fst V Prod.snd hx hv ht
  have he : ∀ᶠ p in (l : Filter ((ι → ℝ) × ℝ)), 0 < p.2 := ht.eventually self_mem_nhdsWithin
  change ∀ᶠ p in (l : Filter ((ι → ℝ) × ℝ)),
    (((value W (X p) - value W p.1) / p.2 : ℝ) : EReal) ≤ (b : EReal)
  filter_upwards [hs.eventually (gt_mem_nhds (h v ha)), he] with p hlt hp
  rw [EReal.coe_le_coe_iff, ← hmax]
  exact (div_le_div_of_nonneg_right (sub_le_sub_left (testFn_le W _ (hunit p) p.1) _)
    hp.le).trans hlt.le

omit [DecidableEq ι] in
theorem convex_subgrad (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Convex ℝ {ξ | IsClarkeSubgradient f x ξ} := by
  intro y hy z hz a b ha hb hab w
  have heq : (a • y + b • z) ⬝ᵥ w = a * (y ⬝ᵥ w) + b * (z ⬝ᵥ w) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [heq]
  have hbnd : a * (y ⬝ᵥ w) + b * (z ⬝ᵥ w) ≤ max (y ⬝ᵥ w) (z ⬝ᵥ w) := calc
    _ ≤ a * max (y ⬝ᵥ w) (z ⬝ᵥ w) + b * max (y ⬝ᵥ w) (z ⬝ᵥ w) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]
  refine (EReal.coe_le_coe_iff.mpr hbnd).trans ?_
  rcases le_total (y ⬝ᵥ w) (z ⬝ᵥ w) with h | h
  · rw [max_eq_right h]
    exact hz w
  · rw [max_eq_left h]
    exact hy w

end ActiveSet

open ActiveSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem thm1_5_clarke_full_proof [Nonempty ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    {ξ | IsClarkeSubgradient (fun y : ι → ℝ => muHat (fun i => Real.exp (y i)) W) x ξ} =
      convexHull ℝ {ξ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
        symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v =
          muHat (fun i => Real.exp (x i)) W • v ∧
        ξ = fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
          ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)} := by
  have hset : {ξ | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
        symPart (scaled (fun i => Real.exp (x i)) W) *ᵥ v =
          muHat (fun i => Real.exp (x i)) W • v ∧
        ξ = fun k => v k * ((scaled (fun i => Real.exp (x i)) W *ᵥ v) k -
          ((scaled (fun i => Real.exp (x i)) W)ᵀ *ᵥ v) k)} =
      grad W x '' active W x := by
    ext ξ
    constructor
    · rintro ⟨v, hv, ht, rfl⟩
      exact ⟨v, ⟨hv, (active_iff W x v hv).mpr ht⟩, rfl⟩
    · rintro ⟨v, ⟨hv, he⟩, rfl⟩
      exact ⟨v, hv, (active_iff W x v hv).mp he, rfl⟩
  rw [hset]
  apply Set.Subset.antisymm
  · intro ξ hξ
    by_contra hnot
    obtain ⟨f, b, hsmall, hbig⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (compact_hull (compact_grad W x)).isClosed hnot
    obtain ⟨w, hw⟩ := represent f
    have h : ∀ v ∈ active W x, grad W x v ⬝ᵥ w < b := by
      intro v hv
      rw [← hw]
      exact hsmall _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
    rw [hw] at hbig
    exact hbig.not_ge (EReal.coe_le_coe_iff.mp ((hξ w).trans (upper W x w b h)))
  · apply convexHull_min _ (convex_subgrad _ _)
    rintro _ ⟨v, ⟨hv, he⟩, rfl⟩
    exact thm1_5_clarke_subgradient_proof W x v hv ((active_iff W x v hv).mp he)

end ConnectomeGain

