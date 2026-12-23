-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ConnectomeGain.Defs.Basic
public import ConnectomeGain.Proofs.Perron
public import ConnectomeGain.Proofs.Wielandt
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sign structure of directed cycles and the sign-cancellation ratio

Walks in the graph of `W` (an edge `j → i` when `W i j ≠ 0`), the decomposition of closed walks
into directed cycles, the balanced-signing criterion for strongly connected graphs (Harary),
the Dale form of the cycle condition, the characterization `χ_EI(W) = 1` for irreducible `|W|`,
and the negative cycle in a Perron-dominant strongly connected component.
-/

@[expose] public section

open Matrix

namespace ConnectomeGain

namespace Cycles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Walks

omit [Fintype ι] [DecidableEq ι]

/-- `f 0 → f 1 → ⋯ → f n` is a walk of length `n` in the graph of `W`. -/
def IsWalk (W : Matrix ι ι ℝ) (n : ℕ) (f : ℕ → ι) : Prop :=
  ∀ k < n, W (f (k + 1)) (f k) ≠ 0

/-- The product of the edge weights along a walk of length `n`. -/
noncomputable def wprod (W : Matrix ι ι ℝ) (n : ℕ) (f : ℕ → ι) : ℝ :=
  ∏ k ∈ Finset.range n, W (f (k + 1)) (f k)

/-- The walk `f` started at step `a`. -/
def shift (f : ℕ → ι) (a : ℕ) : ℕ → ι := fun k => f (a + k)

/-- The walk `f` of length `n` followed by the walk `g` (assuming `f n = g 0`). -/
def wcat (n : ℕ) (f g : ℕ → ι) : ℕ → ι := fun k => if k ≤ n then f k else g (k - n)

/-- The walk `f` of length `n` followed by the vertex `c`. -/
def wext (n : ℕ) (f : ℕ → ι) (c : ι) : ℕ → ι := fun k => if k ≤ n then f k else c

theorem wprod_ne_zero {W : Matrix ι ι ℝ} {n : ℕ} {f : ℕ → ι} (h : IsWalk W n f) :
    wprod W n f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk => h k (Finset.mem_range.mp hk)

theorem wprod_add (W : Matrix ι ι ℝ) (n m : ℕ) (f : ℕ → ι) :
    wprod W (n + m) f = wprod W n f * wprod W m (shift f n) := by
  unfold wprod shift
  rw [Finset.prod_range_add]
  rfl

theorem shift_walk {W : Matrix ι ι ℝ} {n a m : ℕ} {f : ℕ → ι} (h : IsWalk W n f)
    (ham : a + m ≤ n) : IsWalk W m (shift f a) :=
  fun k hk => h (a + k) (by omega)

theorem walk_mono {W : Matrix ι ι ℝ} {n m : ℕ} {f : ℕ → ι} (h : IsWalk W n f) (hmn : m ≤ n) :
    IsWalk W m f :=
  fun k hk => h k (by omega)

theorem wcat_of_le {n k : ℕ} (f g : ℕ → ι) (h : k ≤ n) : wcat n f g k = f k := ite_eq_left h

theorem wcat_of_ge {n k : ℕ} {f g : ℕ → ι} (hfg : f n = g 0) (h : n ≤ k) :
    wcat n f g k = g (k - n) := by
  unfold wcat
  split_ifs with h'
  · obtain rfl : k = n := le_antisymm h' h
    simp [hfg]
  · rfl

theorem wcat_walk {W : Matrix ι ι ℝ} {n m : ℕ} {f g : ℕ → ι} (hf : IsWalk W n f)
    (hg : IsWalk W m g) (hfg : f n = g 0) : IsWalk W (n + m) (wcat n f g) := by
  intro k hk
  by_cases h : k < n
  · rw [wcat_of_le _ _ (by omega : k + 1 ≤ n), wcat_of_le _ _ h.le]
    exact hf k h
  · rw [wcat_of_ge hfg (by omega : n ≤ k + 1), wcat_of_ge hfg (by omega : n ≤ k),
      show k + 1 - n = k - n + 1 by omega]
    exact hg _ (by omega)

theorem wprod_wcat (W : Matrix ι ι ℝ) {n m : ℕ} {f g : ℕ → ι} (hfg : f n = g 0) :
    wprod W (n + m) (wcat n f g) = wprod W n f * wprod W m g := by
  unfold wprod
  rw [Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [wcat_of_le _ _ (by omega : k + 1 ≤ n), wcat_of_le _ _ (by omega : k ≤ n)]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [wcat_of_ge hfg (by omega : n ≤ n + k + 1), wcat_of_ge hfg (by omega : n ≤ n + k),
      show n + k + 1 - n = k + 1 by omega, show n + k - n = k by omega]

theorem wext_walk {W : Matrix ι ι ℝ} {n : ℕ} {f : ℕ → ι} {c : ι} (hf : IsWalk W n f)
    (hc : W c (f n) ≠ 0) : IsWalk W (n + 1) (wext n f c) := by
  intro k hk
  unfold wext
  by_cases h : k < n
  · rw [ite_eq_left (by omega : k + 1 ≤ n), ite_eq_left h.le]
    exact hf k h
  · obtain rfl : k = n := by omega
    rw [ite_eq_right (by omega), ite_eq_left le_rfl]
    exact hc

theorem wprod_wext (W : Matrix ι ι ℝ) (n : ℕ) (f : ℕ → ι) (c : ι) :
    wprod W (n + 1) (wext n f c) = wprod W n f * W c (f n) := by
  unfold wprod
  rw [Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    unfold wext
    rw [ite_eq_left (by omega : k + 1 ≤ n), ite_eq_left (by omega : k ≤ n)]
  · unfold wext
    rw [ite_eq_right (by omega), ite_eq_left le_rfl]

/-- Every reachable vertex is the end of a walk. -/
theorem walk_of_reach {W : Matrix ι ι ℝ} {i j : ι} (h : Reach W i j) :
    ∃ n f, IsWalk W n f ∧ f 0 = i ∧ f n = j := by
  induction h with
  | refl => exact ⟨0, fun _ => i, fun k hk => absurd hk (Nat.not_lt_zero _), rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, f, hf, h0, hn⟩ := ih
    refine ⟨n + 1, wext n f c, wext_walk hf (by rw [hn]; exact hbc), ?_, ?_⟩
    · simp [wext, h0]
    · simp [wext]

end Walks

omit [Fintype ι] [DecidableEq ι] in
/-- A closed walk whose vertices are pairwise distinct is a directed cycle; its product is
positive when every directed cycle has positive product. -/
theorem simple_closed_pos {W : Matrix ι ι ℝ}
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k))
    (m : ℕ) (f : ℕ → ι) (hf : IsWalk W (m + 1) f) (hcl : f (m + 1) = f 0)
    (hinj : ∀ a < m + 1, ∀ b < m + 1, f a = f b → a = b) : 0 < wprod W (m + 1) f := by
  have key : ∀ k : Fin (m + 1), f ((k + 1 : Fin (m + 1)) : ℕ) = f ((k : ℕ) + 1) := by
    intro k
    rw [Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last, hcl]
    · rfl
  have hc : IsDirCycle W (fun k : Fin (m + 1) => f k) := by
    refine ⟨fun a b hab => Fin.ext (hinj a a.isLt b b.isLt hab), fun k => ?_⟩
    show W (f ((k + 1 : Fin (m + 1)) : ℕ)) (f k) ≠ 0
    rw [key]
    exact hf k k.isLt
  have hp := hcyc m _ hc
  have e : ∏ k : Fin (m + 1), W (f ((k + 1 : Fin (m + 1)) : ℕ)) (f k) =
      ∏ k : Fin (m + 1), W (f ((k : ℕ) + 1)) (f k) :=
    Finset.prod_congr rfl fun k _ => by rw [key]
  unfold wprod
  rw [← Fin.prod_univ_eq_prod_range (fun k => W (f (k + 1)) (f k)), ← e]
  exact hp

omit [Fintype ι] in
/-- Every closed walk has positive product when every directed cycle does: a closed walk with
a repeated vertex splits into two shorter closed walks. -/
theorem closed_pos {W : Matrix ι ι ℝ}
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k)) :
    ∀ (n : ℕ) (f : ℕ → ι), IsWalk W n f → f n = f 0 → 0 < wprod W n f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hcl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wprod]
  by_cases hinj : ∀ a < n, ∀ b < n, f a = f b → a = b
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact simple_closed_pos hcyc m f hf hcl hinj
  push Not at hinj
  obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hb
  -- first closed walk: from step `a` to step `a + d + 1`
  have h1 : 0 < wprod W (d + 1) (shift f a) := by
    refine ih (d + 1) (by omega) _ (shift_walk hf (by omega)) ?_
    simp only [shift]
    rw [show a + (d + 1) = a + d + 1 by omega, ← hab, add_zero]
  -- second closed walk: from step `a + d + 1` to the end, then from the start to step `a`
  have hj : shift f (a + d + 1) (e + 1) = f 0 := by
    simp only [shift]
    rw [show a + d + 1 + (e + 1) = a + d + 1 + e + 1 by omega, hcl]
  have h2 : 0 < wprod W (e + 1 + a) (wcat (e + 1) (shift f (a + d + 1)) f) := by
    refine ih (e + 1 + a) (by omega) _ (wcat_walk (shift_walk hf (by omega))
      (walk_mono hf (by omega)) hj) ?_
    rw [wcat_of_ge hj (by omega), wcat_of_le _ _ (Nat.zero_le _),
      show e + 1 + a - (e + 1) = a by omega]
    simp only [shift]
    rw [add_zero, hab]
  have split : wprod W (a + d + 1 + e + 1) f =
      wprod W (d + 1) (shift f a) * wprod W (e + 1 + a) (wcat (e + 1) (shift f (a + d + 1)) f) := by
    rw [wprod_wcat W hj, show a + d + 1 + e + 1 = (a + (d + 1)) + (e + 1) by omega,
      wprod_add W (a + (d + 1)) (e + 1), wprod_add W a (d + 1),
      show a + (d + 1) = a + d + 1 by omega]
    ring
  rw [split]
  exact mul_pos h1 h2

omit [Fintype ι] [DecidableEq ι] in
/-- Strong connectivity of the graph of `W` (an edge `j → i` when `W i j ≠ 0`) follows from
irreducibility of `|W|`. -/
theorem reach_of_irred {W : Matrix ι ι ℝ} (h : (absMat W).IsIrreducible) (i j : ι) :
    Reach W i j := by
  obtain ⟨p, -⟩ := h.connected j i
  have key : ∀ b (p : @Quiver.Path ι (toQuiver (absMat W)) j b), Reach W b j := by
    intro b p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ e ih =>
      refine Relation.ReflTransGen.head ?_ ih
      have := e.down
      simpa [absMat] using this
  exact key i p

omit [Fintype ι] in
/-- Harary's balance criterion, sufficiency: in a strongly connected graph whose directed cycles
all have positive product, a diagonal sign matrix `Σ` gives `Σ W Σ = |W|`. -/
theorem balanced_of_cycles (W : Matrix ι ι ℝ) (hsc : ∀ i j, Reach W i j)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k)) :
    ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j| := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨r⟩⟩
  · exact ⟨fun _ => 1, fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩
  have hw : ∀ i, ∃ n f, IsWalk W n f ∧ f 0 = r ∧ f n = i := fun i => walk_of_reach (hsc r i)
  choose N F hF h0 hN using hw
  -- two walks from `r` to `i` have products of the same sign
  have same : ∀ i n f, IsWalk W n f → f 0 = r → f n = i →
      0 < wprod W (N i) (F i) * wprod W n f := by
    intro i n f hf hf0 hfn
    obtain ⟨n', g, hg, hg0, hgn⟩ := walk_of_reach (hsc i r)
    have c1 := closed_pos hcyc (N i + n') (wcat (N i) (F i) g)
      (wcat_walk (hF i) hg (by rw [hN i, hg0]))
      (by rw [wcat_of_ge (by rw [hN i, hg0]) (by omega), wcat_of_le _ _ (Nat.zero_le _),
        Nat.add_sub_cancel_left, hgn, h0])
    have c2 := closed_pos hcyc (n + n') (wcat n f g)
      (wcat_walk hf hg (by rw [hfn, hg0]))
      (by rw [wcat_of_ge (by rw [hfn, hg0]) (by omega), wcat_of_le _ _ (Nat.zero_le _),
        Nat.add_sub_cancel_left, hgn, hf0])
    rw [wprod_wcat W (by rw [hN i, hg0])] at c1
    rw [wprod_wcat W (by rw [hfn, hg0])] at c2
    have := mul_pos c1 c2
    exact pos_of_mul_pos_left (by nlinarith [this]) (sq_nonneg (wprod W n' g))
  let σ : ι → ℝ := fun i => if 0 < wprod W (N i) (F i) then 1 else -1
  refine ⟨σ, fun i => by unfold σ; split_ifs <;> simp, fun i j => ?_⟩
  by_cases hij : W i j = 0
  · simp [hij]
  have hs := same i (N j + 1) (wext (N j) (F j) i)
    (wext_walk (hF j) (by rw [hN j]; exact hij)) (by simp [wext, h0]) (by simp [wext])
  rw [wprod_wext, hN j] at hs
  have hPi := wprod_ne_zero (hF i)
  have hPj := wprod_ne_zero (hF j)
  have hs' : 0 < (wprod W (N i) (F i) * wprod W (N j) (F j)) * W i j := by linarith [hs]
  unfold σ
  rcases lt_or_gt_of_ne hPi with hi | hi <;> rcases lt_or_gt_of_ne hPj with hj | hj
  · have hw : 0 < W i j := pos_of_mul_pos_right hs' (by nlinarith)
    simp [not_lt.mpr hi.le, not_lt.mpr hj.le, abs_of_pos hw]
  · have hw : W i j < 0 := neg_of_mul_pos_right hs' (by nlinarith)
    simp [not_lt.mpr hi.le, hj, abs_of_neg hw]
  · have hw : W i j < 0 := neg_of_mul_pos_right hs' (by nlinarith)
    simp [hi, not_lt.mpr hj.le, abs_of_neg hw]
  · have hw : 0 < W i j := pos_of_mul_pos_right hs' (by nlinarith)
    simp [hi, hj, abs_of_pos hw]

omit [Fintype ι] [DecidableEq ι] in
/-- Harary's balance criterion, necessity: if `Σ W Σ = |W|`, every directed cycle has positive
product (the signs telescope around the cycle). -/
theorem cycle_pos_of_balanced {W : Matrix ι ι ℝ} {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ∀ i j, σ i * W i j * σ j = |W i j|) {m : ℕ} {c : Fin (m + 1) → ι}
    (hc : IsDirCycle W c) : 0 < ∏ k, W (c (k + 1)) (c k) := by
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have e : ∀ i j, W i j = σ i * |W i j| * σ j := fun i j => by
    rw [← h i j]
    linear_combination (-(W i j) * σ j * σ j) * sq i - W i j * sq j
  have hshift : ∏ k : Fin (m + 1), σ (c (k + 1)) = ∏ k, σ (c k) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  have hsq : (∏ k : Fin (m + 1), σ (c k)) * ∏ k, σ (c k) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => sq (c k)
  have hpos : 0 < ∏ k : Fin (m + 1), |W (c (k + 1)) (c k)| :=
    Finset.prod_pos fun k _ => abs_pos.mpr (hc.2 k)
  calc (0 : ℝ) < ∏ k : Fin (m + 1), |W (c (k + 1)) (c k)| := hpos
    _ = ((∏ k, σ (c (k + 1))) * ∏ k, σ (c k)) * ∏ k, |W (c (k + 1)) (c k)| := by
      rw [hshift, hsq, one_mul]
    _ = ∏ k, W (c (k + 1)) (c k) := by
      rw [Finset.prod_congr rfl fun k _ => e (c (k + 1)) (c k), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
      ring

end Cycles

open Cycles

/-- Harary's criterion for an irreducible `|W|`: a balanced signing exists iff every directed
cycle has positive edge-sign product. -/
theorem thm2_2_cycles_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hirr : (absMat W).IsIrreducible) :
    (∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j|) ↔
      ∀ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c → 0 < ∏ k, W (c (k + 1)) (c k) := by
  constructor
  · rintro ⟨σ, hσ, h⟩ m c hc
    exact cycle_pos_of_balanced hσ h hc
  · exact balanced_of_cycles W (reach_of_irred hirr)

/-- For `W = A diag(s)` with `A ≥ 0`, `s ∈ {±1}`, a directed cycle has positive product iff it
passes through an even number of vertices with `s = -1`. -/
theorem thm2_2_dale_cycle_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (m : ℕ) (c : Fin (m + 1) → ι)
    (hc : IsDirCycle (A * diagonal s) c) :
    0 < ∏ k, (A * diagonal s) (c (k + 1)) (c k) ↔
      Even (Finset.univ.filter (fun k => s (c k) = -1)).card := by
  obtain ⟨-, hedge⟩ := hc
  simp only [mul_diagonal] at hedge ⊢
  rw [Finset.prod_mul_distrib]
  have hpos : 0 < ∏ k, A (c (k + 1)) (c k) := Finset.prod_pos fun k _ =>
    lt_of_le_of_ne (hA _ _) (Ne.symm (left_ne_zero_of_mul (hedge k)))
  have hsign : ∏ k, s (c k) = (-1) ^ (Finset.univ.filter (fun k => s (c k) = -1)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => s (c k) = -1),
      Finset.prod_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.prod_const]
    rw [Finset.prod_eq_one (fun k hk => ?_), mul_one]
    have := (Finset.mem_filter.mp hk).2
    rcases hs (c k) with h | h
    · exact h
    · exact absurd h this
  rw [hsign, mul_pos_iff_of_pos_left hpos]
  rcases Nat.even_or_odd (Finset.univ.filter (fun k => s (c k) = -1)).card with h | h
  · simp [h.neg_one_pow, h]
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h]

namespace Cycles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix over an empty index type has empty spectrum, so a positive spectral radius forces a
nonempty index type. -/
theorem nonempty_of_rad_pos {A : Matrix ι ι ℝ} (h : 0 < specRad A) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have : spectrum ℂ (cplx A) = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [Spectral.mem_det, Matrix.det_isEmpty]
    exact one_ne_zero
  rw [specRad, this, Set.image_empty, Real.sSup_empty] at h
  exact lt_irrefl _ h

/-- Domination by a nonnegative matrix: if `‖B i j‖ ≤ A i j` and `1 - t A` is nonsingular for
`t ∈ [0, 1/r]`, every eigenvalue of `B` has modulus below `r`. -/
theorem dom_lt [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (B : Matrix ι ι ℂ)
    (hB : ∀ i j, ‖B i j‖ ≤ A i j) (r : ℝ) (hr : 0 < r)
    (hd : ∀ t ∈ Set.Icc 0 r⁻¹, (1 - t • A).det ≠ 0) {z : ℂ} (hz : z ∈ spectrum ℂ B) :
    ‖z‖ < r := by
  obtain ⟨v, hv, he⟩ := Spectral.mem_vec.mp hz
  obtain ⟨y, hy, heq⟩ := Spectral.positive_resolvent A hA r⁻¹ (by positivity) hd
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖ / y i)
    Finset.univ_nonempty
  let c := ‖v i‖ / y i
  have bound (j : ι) : ‖v j‖ ≤ c * y j := (div_le_iff₀ (hy j)).mp (hmax j (Finset.mem_univ j))
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hc : 0 < c := pos_of_mul_pos_left ((norm_pos_iff.mpr hj).trans_le (bound j)) (hy j).le
  have hi : c * y i = ‖v i‖ := div_mul_cancel₀ _ (hy i).ne'
  have hlt : (A *ᵥ y) i < r * y i := by
    have h := heq i
    field_simp at h
    linarith
  have hest : ‖z‖ * ‖v i‖ < r * ‖v i‖ := calc
    ‖z‖ * ‖v i‖ = ‖(B *ᵥ v) i‖ := by rw [he, Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ∑ j, ‖B i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, c * (A i j * y j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, mul_left_comm c]
      exact mul_le_mul (hB i j) (bound j) (norm_nonneg _) (hA i j)
    _ = c * (A *ᵥ y) i := by rw [← Finset.mul_sum]; rfl
    _ < c * (r * y i) := mul_lt_mul_of_pos_left hlt hc
    _ = r * ‖v i‖ := by rw [mul_left_comm, hi]
  exact lt_of_mul_lt_mul_right hest (norm_nonneg _)

/-- Wielandt's inequality: every eigenvalue of `W` has modulus at most `ρ(|W|)`. -/
theorem norm_le_rad_abs [Nonempty ι] (W : Matrix ι ι ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (cplx W)) : ‖z‖ ≤ specRad (absMat W) := by
  have hA : ∀ i j, 0 ≤ absMat W i j := fun i j => abs_nonneg (W i j)
  obtain ⟨z0, -, hn0⟩ := Spectral.realizes (cplx (absMat W)) (fun z => ‖z‖)
  have hn0' : ‖z0‖ = specRad (absMat W) := hn0
  have hρ0 : 0 ≤ specRad (absMat W) := hn0' ▸ norm_nonneg z0
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := hρ0.trans_lt hr
  refine (dom_lt (absMat W) hA (cplx W) (fun i j => ?_) r hr0
    (Spectral.initial_segment _ hr0 fun x hx => ?_) hz).le
  · simp [cplx, absMat]
  · have := Spectral.norm_le hx
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact ((le_abs_self x).trans this).trans_lt hr

/-- The spectral abscissa of `W` is at most `ρ(|W|)`. -/
theorem specAbs_le_rad_abs [Nonempty ι] (W : Matrix ι ι ℝ) :
    specAbs W ≤ specRad (absMat W) := by
  obtain ⟨z, hz, hre⟩ := Spectral.realizes (cplx W) Complex.re
  have hre' : z.re = specAbs W := hre
  rw [← hre']
  exact (Complex.re_le_norm z).trans (norm_le_rad_abs W hz)

/-- A balanced signing `Σ W Σ = |W|` makes `W` similar to `|W|`, so every eigenvalue of `|W|`
is an eigenvalue of `W`. -/
theorem spec_abs_sub {W : Matrix ι ι ℝ} {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ∀ i j, σ i * W i j * σ j = |W i j|) {z : ℂ}
    (hz : z ∈ spectrum ℂ (cplx (absMat W))) : z ∈ spectrum ℂ (cplx W) := by
  obtain ⟨v, hv, he⟩ := Spectral.mem_vec.mp hz
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have e : ∀ i j, W i j = σ i * |W i j| * σ j := fun i j => by
    rw [← h i j]
    linear_combination (-(W i j) * σ j * σ j) * sq i - W i j * sq j
  refine Spectral.mem_vec.mpr ⟨fun i => (σ i : ℂ) * v i, fun h0 => hv ?_, ?_⟩
  · funext i
    have hi := congrFun h0 i
    have hσi : (σ i : ℂ) ≠ 0 := by rcases hσ i with h | h <;> simp [h]
    simpa [hσi] using hi
  · funext i
    have hi := congrFun he i
    simp only [mulVec, dotProduct, cplx, absMat, map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc ∑ j, (W i j : ℂ) * ((σ j : ℂ) * v j)
        = (σ i : ℂ) * ∑ j, ((|W i j| : ℝ) : ℂ) * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hW : (W i j : ℂ) = (σ i : ℂ) * ((|W i j| : ℝ) : ℂ) * (σ j : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← e i j]
          have hs : (σ j : ℂ) * (σ j : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, sq j, Complex.ofReal_one]
          linear_combination ((σ j : ℂ) * v j) * hW +
            ((σ i : ℂ) * ((|W i j| : ℝ) : ℂ) * v j) * hs
      _ = z * ((σ i : ℂ) * v i) := by rw [hi]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- Inside a strongly connected component, paths between its vertices stay in it, so the
principal submatrix on the component is strongly connected. -/
theorem reach_sub {W : Matrix ι ι ℝ} {C : Finset ι} (hC : IsSCC W C) (a b : C) :
    Reach (subMat W C) a b := by
  have claim : ∀ k, Relation.ReflTransGen (fun x y => W y x ≠ 0) (a : ι) k → Reach W k a →
      ∃ hk : k ∈ C, Reach (subMat W C) a ⟨k, hk⟩ := by
    intro k hak
    induction hak with
    | refl => exact fun _ => ⟨a.2, Relation.ReflTransGen.refl⟩
    | @tail x y hax hxy ih =>
      intro hya
      have hxa : Reach W x a := Relation.ReflTransGen.head hxy hya
      obtain ⟨hx, hr⟩ := ih hxa
      have hy : y ∈ C := hC.2.2 a a.2 y (Relation.ReflTransGen.tail hax hxy) hya
      exact ⟨hy, Relation.ReflTransGen.tail hr (show subMat W C ⟨y, hy⟩ ⟨x, hx⟩ ≠ 0 from hxy)⟩
  obtain ⟨_, h⟩ := claim b (hC.2.1 a a.2 b b.2) (hC.2.1 b b.2 a a.2)
  exact h

/-- Every real eigenvalue of the principal submatrix on a strongly connected component is an
eigenvalue of `W`: ordering the vertices as (reachable from the component but outside it,
the component, the rest) makes `t I - W` block triangular. -/
theorem scc_spec {W : Matrix ι ι ℝ} {C : Finset ι} (hC : IsSCC W C) {t : ℝ}
    (ht : t ∈ spectrum ℝ (subMat W C)) : t ∈ spectrum ℝ W := by
  classical
  obtain ⟨i0, hi0⟩ := hC.1
  let b : ι → ℕ := fun k => if k ∈ C then 1 else if Reach W i0 k then 0 else 2
  have hBT : (t • (1 : Matrix ι ι ℝ) - W).BlockTriangular b := by
    intro i j hji
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hji
    rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hne, smul_zero, zero_sub, neg_eq_zero]
    by_contra hW
    have hedge : Reach W j i := Relation.ReflTransGen.single hW
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · simp [b, hiC, hjC] at hji
      · by_cases hr : Reach W i0 j
        · exact hjC (hC.2.2 i0 hi0 j hr
            (Relation.ReflTransGen.trans hedge (hC.2.1 i hiC i0 hi0)))
        · simp [b, hiC, hjC, hr] at hji
    · by_cases hri : Reach W i0 i
      · simp [b, hiC, hri] at hji
      · have hjC : j ∉ C := fun hjC =>
          hri (Relation.ReflTransGen.trans (hC.2.1 i0 hi0 j hjC) hedge)
        have hrj : ¬ Reach W i0 j := fun hrj => hri (Relation.ReflTransGen.trans hrj hedge)
        simp [b, hiC, hri, hjC, hrj] at hji
  rw [Spectral.mem_det] at ht ⊢
  rw [hBT.det]
  refine Finset.prod_eq_zero (i := 1)
    (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by simp [b, hi0]⟩) ?_
  have hb : ∀ k, k ∈ C ↔ b k = 1 := fun k => by
    simp only [b]
    split_ifs <;> simp_all
  let e : C ≃ {a // b a = 1} := Equiv.subtypeEquivRight hb
  rw [← Matrix.det_submatrix_equiv_self e, ← ht]
  congr 1
  ext x y
  change (t • (1 : Matrix ι ι ℝ) - W) (x : ι) (y : ι) = (t • (1 : Matrix C C ℝ) - subMat W C) x y
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [subMat]
  · rw [one_apply_ne hxy, one_apply_ne (fun h => hxy (Subtype.ext h))]
    rfl

end Cycles

/-- `χ_EI(W) = 1` iff `W` has a balanced signing, for irreducible `|W|` with `ρ(|W|) > 0`. -/
theorem thm2_2_wielandt_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hirr : (absMat W).IsIrreducible)
    (hρ : 0 < specRad (absMat W)) :
    chiEI W = 1 ↔ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i j, σ i * W i j * σ j = |W i j| := by
  have := nonempty_of_rad_pos hρ
  constructor
  · intro hχ
    have hα : specAbs W = specRad (absMat W) := by
      unfold chiEI at hχ
      rwa [div_eq_one_iff_eq hρ.ne'] at hχ
    obtain ⟨z, hz, hre⟩ := Spectral.realizes (cplx W) Complex.re
    have hre' : z.re = specRad (absMat W) := hα ▸ hre
    have hzn := norm_le_rad_abs W hz
    have hz_eq : z = (specRad (absMat W) : ℂ) := by
      have h1 : z.re = ‖z‖ := le_antisymm (Complex.re_le_norm z) (hre' ▸ hzn)
      have h2 := Complex.nonneg_iff.mp (Complex.re_eq_norm.mp h1)
      apply Complex.ext
      · simp [hre']
      · simpa using h2.2.symm
    rw [hz_eq] at hz
    exact Balance.signs W hirr hρ hz
  · rintro ⟨σ, hσ, h⟩
    have hmem : (specRad (absMat W) : ℂ) ∈ spectrum ℂ (cplx W) :=
      spec_abs_sub hσ h (Spectral.perron _ fun i j => abs_nonneg (W i j))
    have hge : specRad (absMat W) ≤ specAbs W := by
      simpa using Spectral.re_le hmem
    unfold chiEI
    rw [div_eq_one_iff_eq hρ.ne']
    exact le_antisymm (specAbs_le_rad_abs W) hge

/-- Dale form: for an irreducible `W = A diag(s)`, `χ_EI(W) = 1` iff every directed cycle passes
through an even number of vertices with `s = -1`. -/
theorem thm2_2_dale_chi_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ι → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (hirr : (absMat (A * diagonal s)).IsIrreducible)
    (hρ : 0 < specRad (absMat (A * diagonal s))) :
    chiEI (A * diagonal s) = 1 ↔ ∀ (m : ℕ) (c : Fin (m + 1) → ι),
      IsDirCycle (A * diagonal s) c → Even (Finset.univ.filter (fun k => s (c k) = -1)).card := by
  rw [thm2_2_wielandt_proof _ hirr hρ, thm2_2_cycles_proof _ hirr]
  refine forall_congr' fun m => forall_congr' fun c => ?_
  exact ⟨fun h hc => (thm2_2_dale_cycle_proof A hA s hs m c hc).mp (h hc),
    fun h hc => (thm2_2_dale_cycle_proof A hA s hs m c hc).mpr (h hc)⟩

/-- If `ρ(|W|) > 0` and `χ_EI(W) < 1`, every strongly connected component `C` with
`ρ(|W_CC|) = ρ(|W|)` contains a directed cycle with negative product: otherwise `W_CC` would be
balanced, hence `ρ(|W|)` would be an eigenvalue of `W_CC` and of `W`, forcing `χ_EI(W) ≥ 1`. -/
theorem thm2_2_reducible_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hρ : 0 < specRad (absMat W)) (hχ : chiEI W < 1)
    (C : Finset ι) (hC : IsSCC W C)
    (hdom : specRad (absMat (subMat W C)) = specRad (absMat W)) :
    ∃ (m : ℕ) (c : Fin (m + 1) → ι), IsDirCycle W c ∧ (∀ k, c k ∈ C) ∧
      ∏ k, W (c (k + 1)) (c k) < 0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i0, hi0⟩ := hC.1
  have : Nonempty C := ⟨⟨i0, hi0⟩⟩
  have hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → C), IsDirCycle (subMat W C) c →
      0 < ∏ k, subMat W C (c (k + 1)) (c k) := by
    intro m c hc
    have h1 : IsDirCycle W (fun k => (c k : ι)) :=
      ⟨fun a b h => hc.1 (Subtype.ext h), fun k => hc.2 k⟩
    refine lt_of_le_of_ne (hneg m _ h1 fun k => (c k).2) (Ne.symm ?_)
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hc.2 k
  obtain ⟨σ, hσ, hbal⟩ := balanced_of_cycles (subMat W C) (reach_sub hC) hcyc
  have hmemC : (specRad (absMat W) : ℂ) ∈ spectrum ℂ (cplx (subMat W C)) := by
    rw [← hdom]
    exact spec_abs_sub hσ hbal (Spectral.perron _ fun i j => abs_nonneg _)
  have hW : specRad (absMat W) ∈ spectrum ℝ W := scc_spec hC (Spectral.real_mem.mp hmemC)
  have hle : specRad (absMat W) ≤ specAbs W := by
    simpa using Spectral.re_le (Spectral.real_mem.mpr hW)
  have : 1 ≤ chiEI W := by
    unfold chiEI
    rw [le_div_iff₀ hρ]
    linarith
  linarith

end ConnectomeGain
