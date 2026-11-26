import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! Concrete finite order statistics with ties, via minimum over k-subset maxima. -/
namespace TailTransfer

noncomputable def subsetMaximum {ι : Type*} (x : ι → ℝ) (s : Finset ι) : ℝ :=
  if h : s.Nonempty then s.sup' h x else 0

noncomputable def kthValue {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) : ℝ :=
  (s.powersetCard k).inf' (Finset.powersetCard_nonempty.mpr hk) (subsetMaximum x)

theorem kthValue_rank {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) (hkpos : 0 < k) :
    k ≤ (s.filter (fun j => x j ≤ kthValue x s k hk)).card := by
  classical
  let pool := s.powersetCard k
  have hpool : pool.Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' hpool (subsetMaximum x)
  have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
  have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  have htne : t.Nonempty := Finset.card_pos.mp (hcard ▸ hkpos)
  have hsub : t ⊆ s.filter (fun j => x j ≤ kthValue x s k hk) := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨hts hj, ?_⟩
    have hmax : x j ≤ t.sup' htne x := Finset.le_sup' x hj
    have heq' : kthValue x s k hk = t.sup' htne x := by
      simpa [kthValue, pool, subsetMaximum, htne] using heq
    rw [heq']
    exact hmax
  have := Finset.card_le_card hsub
  omega

/-- The concrete value is below a bound exactly when at least k source
    entries are below that bound, including ties. -/
theorem kthValue_le_iff {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) (hkpos : 0 < k) (a : ℝ) :
    kthValue x s k hk ≤ a ↔ k ≤ (s.filter (fun j => x j ≤ a)).card := by
  classical
  constructor
  · intro hle
    have hrank := kthValue_rank x s k hk hkpos
    apply le_trans hrank
    apply Finset.card_le_card
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj'.1, le_trans hj'.2 hle⟩
  · intro hcount
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hcount
    have htpool : t ∈ s.powersetCard k := Finset.mem_powersetCard.mpr
      ⟨fun j hj => (Finset.mem_filter.mp (htsub hj)).1, htcard⟩
    have htne : t.Nonempty := Finset.card_pos.mp (htcard ▸ hkpos)
    have hmax : t.sup' htne x ≤ a := by
      apply Finset.sup'_le htne x
      intro j hj
      exact (Finset.mem_filter.mp (htsub hj)).2
    have hmin := Finset.inf'_le (subsetMaximum x) htpool
    change kthValue x s k hk ≤ a
    exact le_trans hmin (by simpa [subsetMaximum, htne] using hmax)

/-- Finite order statistics are nondecreasing in their rank. -/
theorem kthValue_mono_rank {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (s : Finset ι) (k l : ℕ) (hk : k ≤ s.card) (hl : l ≤ s.card)
    (hkpos : 0 < k) (hlpos : 0 < l) (hkl : k ≤ l) :
    kthValue x s k hk ≤ kthValue x s l hl := by
  apply (kthValue_le_iff x s k hk hkpos _).2
  exact hkl.trans (kthValue_rank x s l hl hlpos)

/-- Reindexing source tasks does not change the order statistic. -/
theorem kthValue_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (x : κ → ℝ) (s : Finset ι) (k : ℕ)
    (hk : k ≤ s.card) (hkpos : 0 < k) :
    kthValue (fun i => x (e i)) s k hk =
      kthValue x (s.map e.toEmbedding) k (by simpa using hk) := by
  classical
  have hcount : ∀ a : ℝ,
      ((s.map e.toEmbedding).filter (fun j => x j ≤ a)).card =
        (s.filter (fun i => x (e i) ≤ a)).card := by
    intro a
    rw [Finset.filter_map, Finset.card_map]
    rfl
  apply le_antisymm
  · apply (kthValue_le_iff _ _ _ _ hkpos _).2
    rw [← hcount]
    exact kthValue_rank x (s.map e.toEmbedding) k (by simpa using hk) hkpos
  · apply (kthValue_le_iff _ _ _ _ hkpos _).2
    rw [hcount]
    exact kthValue_rank (fun i => x (e i)) s k hk hkpos

/-- Applying a nondecreasing score transformation commutes with every
    positive-rank order statistic, even in the presence of ties. -/
theorem kthValue_monotone_transform {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) (hkpos : 0 < k)
    (g : ℝ → ℝ) (hg : Monotone g) :
    kthValue (fun i => g (x i)) s k hk = g (kthValue x s k hk) := by
  classical
  let pool := s.powersetCard k
  have hp : pool.Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hsub : ∀ t ∈ pool,
      subsetMaximum (fun i => g (x i)) t = g (subsetMaximum x t) := by
    intro t ht
    have hcard := (Finset.mem_powersetCard.mp ht).2
    have htne : t.Nonempty := Finset.card_pos.mp (hcard ▸ hkpos)
    simp only [subsetMaximum, htne, dite_true]
    exact (Finset.comp_sup'_eq_sup'_comp htne g (fun a b => hg.map_max)).symm
  unfold kthValue
  have heq := Finset.comp_inf'_eq_inf'_comp hp (f := subsetMaximum x) g
    (fun a b => hg.map_min)
  rw [heq]
  change pool.inf' hp (subsetMaximum (fun i => g (x i))) = pool.inf' hp (g ∘ subsetMaximum x)
  apply Finset.inf'_congr hp rfl
  intro t ht
  exact hsub t ht

/-- A finite subset maximum is a measurable function of its input vector. -/
theorem measurable_subsetMaximum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) : Measurable (fun x : ι → ℝ => subsetMaximum x s) := by
  classical
  by_cases h : s.Nonempty
  · have hm : Measurable (s.sup' h (fun i (x : ι → ℝ) => x i)) := by
      apply Finset.measurable_sup' h
      intro i _
      exact measurable_pi_apply i
    convert hm using 1
    funext x
    simp [subsetMaximum, h, Finset.sup'_apply]
  · simpa [subsetMaximum, h] using (measurable_const : Measurable (fun _ : ι → ℝ => (0 : ℝ)))

/-- Each concrete finite order statistic is measurable. -/
theorem measurable_kthValue {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) :
    Measurable (fun x : ι → ℝ => kthValue x s k hk) := by
  classical
  have hpool : (s.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hm : Measurable ((s.powersetCard k).inf' hpool
      (fun t (x : ι → ℝ) => subsetMaximum x t)) := by
    apply Finset.inf'_induction hpool
    · intro f hf g hg
      exact hf.inf hg
    · intro t _
      exact measurable_subsetMaximum t
  convert hm using 1
  funext x
  simp [kthValue, Finset.inf'_apply]

#print axioms kthValue_rank
#print axioms kthValue_le_iff
#print axioms kthValue_mono_rank
#print axioms kthValue_map
#print axioms kthValue_monotone_transform
#print axioms measurable_kthValue
end TailTransfer
