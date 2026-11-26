import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-!
Elementary steps toward formalizing the two propositions in the manuscript.
These lemmas are not full proofs of either proposition. See README.md.
-/

namespace TailTransfer

/-- The variance polynomial in Proposition 1 is the square of the linearized
    influence function, expanded before integrating. -/
theorem influence_square (z c : ℝ) :
    (z + (c / 2) * (z ^ 2 - 1)) ^ 2 =
      z ^ 2 + c * (z ^ 3 - z) + (c ^ 2 / 4) * (z ^ 4 - 2 * z ^ 2 + 1) := by
  ring

/-- Under mean zero and variance one, the expectation of that expansion is the
    skewness/kurtosis polynomial in the paper. The integration step and CLT
    are not assumptions or claims of this purely algebraic lemma. -/
theorem moment_polynomial (c γ κ : ℝ) :
    1 + c * (γ - 0) + (c ^ 2 / 4) * (κ - 2 * 1 + 1) =
      1 + c * γ + c ^ 2 * (κ - 1) / 4 := by
  ring

/-- Integrated second moment of the linearized influence function under a
    standardized distribution. The four moment integrability hypotheses are
    explicit here; obtaining them from a finite fourth moment is separate. -/
theorem influence_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (c γ κ : ℝ)
    (h1 : MeasureTheory.Integrable (fun ω => Z ω) μ)
    (h2 : MeasureTheory.Integrable (fun ω => Z ω ^ 2) μ)
    (h3 : MeasureTheory.Integrable (fun ω => Z ω ^ 3) μ)
    (h4 : MeasureTheory.Integrable (fun ω => Z ω ^ 4) μ)
    (m1 : (∫ ω, Z ω ∂μ) = 0)
    (m2 : (∫ ω, Z ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z ω ^ 3 ∂μ) = γ)
    (m4 : (∫ ω, Z ω ^ 4 ∂μ) = κ) :
    (∫ ω, (Z ω + (c/2) * (Z ω ^ 2 - 1)) ^ 2 ∂μ) =
      1 + c * γ + c ^ 2 * (κ - 1) / 4 := by
  have h31 : MeasureTheory.Integrable (fun ω => Z ω ^ 3 - Z ω) μ := h3.sub h1
  have h42 : MeasureTheory.Integrable (fun ω => Z ω ^ 4 - 2 * Z ω ^ 2 + 1) μ :=
    (h4.sub (h2.const_mul 2)).add (MeasureTheory.integrable_const 1)
  have hmid : MeasureTheory.Integrable (fun ω => Z ω ^ 2 + c * (Z ω ^ 3 - Z ω)) μ :=
    h2.add (h31.const_mul c)
  calc
    (∫ ω, (Z ω + (c/2) * (Z ω ^ 2 - 1)) ^ 2 ∂μ) =
      ∫ ω, (Z ω ^ 2 + c * (Z ω ^ 3 - Z ω)) + (c ^ 2 / 4) * (Z ω ^ 4 - 2 * Z ω ^ 2 + 1) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ω
        exact influence_square (Z ω) c
    _ = (∫ ω, Z ω ^ 2 ∂μ) + c * ((∫ ω, Z ω ^ 3 ∂μ) - (∫ ω, Z ω ∂μ)) +
        (c ^ 2 / 4) * ((∫ ω, Z ω ^ 4 ∂μ) - 2 * (∫ ω, Z ω ^ 2 ∂μ) + 1) := by
        rw [MeasureTheory.integral_add hmid (h42.const_mul (c ^ 2 / 4))]
        rw [MeasureTheory.integral_add h2 (h31.const_mul c)]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub h3 h1]
        rw [MeasureTheory.integral_const_mul]
        have h42int : (∫ ω, Z ω ^ 4 - 2 * Z ω ^ 2 + 1 ∂μ) =
            (∫ ω, Z ω ^ 4 ∂μ) - 2 * (∫ ω, Z ω ^ 2 ∂μ) + 1 := by
          have heq := MeasureTheory.integral_add (h4.sub (h2.const_mul 2)) (MeasureTheory.integrable_const (1 : ℝ))
          simp only [Pi.sub_apply] at heq
          rw [heq, MeasureTheory.integral_sub h4 (h2.const_mul 2), MeasureTheory.integral_const_mul]
          simp [MeasureTheory.integral_const]
        rw [h42int]
    _ = 1 + c * γ + c ^ 2 * (κ - 1) / 4 := by rw [m1, m2, m3, m4]; ring

/-- For any finite collection, at most `N-k` entries can have at least `k`
    entries strictly below them. This deterministic rank count permits ties.
    It is the combinatorial core of the exchangeable-rank argument. -/
theorem count_large_strict_ranks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) :
    (Finset.univ.filter (fun i => k ≤ (Finset.univ.filter (fun j => x j < x i)).card)).card
      + k ≤ Fintype.card ι ∨
    (Finset.univ.filter (fun i => k ≤ (Finset.univ.filter (fun j => x j < x i)).card)).card = 0 := by
  classical
  let bad : Finset ι := Finset.univ.filter (fun i => k ≤ (Finset.univ.filter (fun j => x j < x i)).card)
  by_cases h : bad.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image bad x h
    let below : Finset ι := Finset.univ.filter (fun j => x j < x i)
    have hk : k ≤ below.card := (Finset.mem_filter.mp hi).2
    have hsub : below ⊆ Finset.univ.filter (fun j => j ∉ bad) := by
      intro j hj
      have hlt : x j < x i := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ j, ?_⟩
      intro hjbad
      exact (not_lt_of_ge (hmin j hjbad)) hlt
    have hcard : below.card ≤ (Finset.univ.filter (fun j => j ∉ bad)).card := Finset.card_le_card hsub
    have hpartition : bad.card + (Finset.univ.filter (fun j => j ∉ bad)).card = Fintype.card ι := by
      simpa [bad] using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun i => k ≤ (Finset.univ.filter (fun j => x j < x i)).card))
    left
    change bad.card + k ≤ Fintype.card ι
    omega
  · right
    change bad.card = 0
    exact Finset.not_nonempty_iff_eq_empty.mp h ▸ rfl

/-- If each leave-one-out threshold has at least `k` source scores at or below
    it, at most `N-k` targets can exceed their respective thresholds. This
    covers ties and does not assume random data. -/
theorem count_threshold_exceedances {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x threshold : ι → ℝ) (k : ℕ)
    (horder : ∀ i, k ≤ ((Finset.univ.erase i).filter (fun j => x j ≤ threshold i)).card) :
    (Finset.univ.filter (fun i => threshold i < x i)).card + k ≤ Fintype.card ι ∨
    (Finset.univ.filter (fun i => threshold i < x i)).card = 0 := by
  classical
  let fail := Finset.univ.filter (fun i => threshold i < x i)
  let high := Finset.univ.filter (fun i => k ≤ (Finset.univ.filter (fun j => x j < x i)).card)
  have hsub : fail ⊆ high := by
    intro i hi
    have hlt : threshold i < x i := (Finset.mem_filter.mp hi).2
    have hc : ((Finset.univ.erase i).filter (fun j => x j ≤ threshold i)).card ≤
        (Finset.univ.filter (fun j => x j < x i)).card := by
      apply Finset.card_le_card
      intro j hj
      have hle : x j ≤ threshold i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_lt hle hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_trans (horder i) hc⟩
  have hc := Finset.card_le_card hsub
  rcases count_large_strict_ranks x k with h | h
  · left
    change fail.card + k ≤ Fintype.card ι
    change high.card + k ≤ Fintype.card ι at h
    omega
  · right
    change fail.card = 0
    change high.card = 0 at h
    omega

/-- Uniformly choosing one of the finite collection as target produces an
    exceedance fraction at most `(N-k)/N`. This is a count-based probability
    bound, not yet a formalization of exchangeable random tasks. -/
theorem uniform_target_exceedance_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x threshold : ι → ℝ) (k : ℕ) (hN : 0 < Fintype.card ι)
    (hk : k ≤ Fintype.card ι)
    (horder : ∀ i, k ≤ ((Finset.univ.erase i).filter (fun j => x j ≤ threshold i)).card) :
    ((Finset.univ.filter (fun i => threshold i < x i)).card : ℝ) / (Fintype.card ι : ℝ)
      ≤ ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have hc : (Finset.univ.filter (fun i => threshold i < x i)).card ≤ Fintype.card ι - k := by
    rcases count_threshold_exceedances x threshold k horder with h | h
    · omega
    · omega
  have hc' : ((Finset.univ.filter (fun i => threshold i < x i)).card : ℝ) ≤
      ((Fintype.card ι - k : ℕ) : ℝ) := by exact_mod_cast hc
  exact div_le_div_of_nonneg_right hc' (by exact_mod_cast (Nat.le_of_lt hN))

/-- Finite probability-space version. Equal marginal exceedance probability
    is an explicit assumption; relating it to an exchangeable random task
    vector, and to the paper's operational risk, remains future work. -/
theorem finite_equal_marginal_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq Ω] [DecidableEq ι]
    (x threshold : Ω → ι → ℝ) (k : ℕ) (w : Ω → ℝ) (p : ℝ)
    (hN : 0 < Fintype.card ι) (hk : k ≤ Fintype.card ι)
    (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hequal : ∀ i, (∑ ω, if threshold ω i < x ω i then w ω else 0) = p) :
    p ≤ ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have hNreal : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  apply (le_div_iff₀ hNreal).2
  have havg : (∑ i : ι, ∑ ω : Ω, (if threshold ω i < x ω i then w ω else 0)) =
      (Fintype.card ι : ℝ) * p := by simp [hequal, mul_comm]
  have hsum : (∑ i : ι, ∑ ω : Ω, (if threshold ω i < x ω i then w ω else 0)) ≤
      ((Fintype.card ι - k : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      (∑ ω : Ω, ∑ i : ι, (if threshold ω i < x ω i then w ω else 0)) =
          ∑ ω : Ω, w ω * ((Finset.univ.filter (fun i => threshold ω i < x ω i)).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [← Finset.sum_boole (R := ℝ) (fun i => threshold ω i < x ω i) Finset.univ]
            rw [Finset.mul_sum]
            simp [mul_ite]
      _ ≤ ∑ ω : Ω, w ω * ((Fintype.card ι - k : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro ω _
            apply mul_le_mul_of_nonneg_left _ (hw ω)
            have hc : (Finset.univ.filter (fun i => threshold ω i < x ω i)).card ≤ Fintype.card ι - k := by
              rcases count_threshold_exceedances (x ω) (threshold ω) k (horder ω) with h | h <;> omega
            exact_mod_cast hc
      _ = ((Fintype.card ι - k : ℕ) : ℝ) := by rw [← Finset.sum_mul, hnorm]; simp
  rw [havg] at hsum
  nlinarith

/-- Weight-preserving relabelings of the finite sample space that carry the
    designated failure event to each other failure event imply equal marginal
    failure probabilities. -/
theorem equal_marginals_of_symmetry {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq Ω] [DecidableEq ι] (x threshold : Ω → ι → ℝ) (w : Ω → ℝ)
    (target : ι)
    (hsymmetry : ∀ i, ∃ e : Ω ≃ Ω, (∀ ω, w (e ω) = w ω) ∧
      (∀ ω, threshold (e ω) i < x (e ω) i ↔ threshold ω target < x ω target)) :
    ∀ i, (∑ ω, if threshold ω i < x ω i then w ω else 0) =
      (∑ ω, if threshold ω target < x ω target then w ω else 0) := by
  classical
  intro i
  obtain ⟨e, hw, he⟩ := hsymmetry i
  apply (Fintype.sum_equiv e _ _ _).symm
  intro ω
  simp [he ω, hw ω]

/-- Finite-outcome risk-control statement: if required-constant domination
    implies controlled operational risk and the leave-one-out rank failures
    have equal marginal probability, then the probability of uncontrolled
    risk on the chosen target is at most `(N-k)/N`. The equal-marginal and
    domination hypotheses must still be derived from the full paper model. -/
theorem finite_conservative_risk_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq Ω] [DecidableEq ι]
    (x threshold risk : Ω → ι → ℝ) (β : ℝ) (k : ℕ) (w : Ω → ℝ) (p : ℝ)
    (hN : 0 < Fintype.card ι) (hk : k ≤ Fintype.card ι)
    (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hequal : ∀ i, (∑ ω, if threshold ω i < x ω i then w ω else 0) = p)
    (hgood : ∀ ω i, x ω i ≤ threshold ω i → risk ω i ≤ β)
    (target : ι) :
    (∑ ω, if β < risk ω target then w ω else 0) ≤
      ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have hcontain : ∀ ω, β < risk ω target → threshold ω target < x ω target := by
    intro ω hbad
    by_contra h
    have hs := hgood ω target (le_of_not_gt h)
    linarith
  calc
    (∑ ω, if β < risk ω target then w ω else 0) ≤
        ∑ ω, if threshold ω target < x ω target then w ω else 0 := by
          apply Finset.sum_le_sum
          intro ω _
          split_ifs with hb hr
          · exact le_refl _
          · exact False.elim (hr (hcontain ω hb))
          · exact hw ω
          · exact le_refl _
    _ = p := hequal target
    _ ≤ _ := finite_equal_marginal_bound x threshold k w p hN hk hw hnorm horder hequal

/-- A finite-sample-space corollary that derives equal failure marginals
    from weight-preserving symmetries. It still assumes the sample-space
    symmetries and required-constant domination explicitly. -/
theorem finite_symmetric_conservative_risk {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq Ω] [DecidableEq ι]
    (x threshold risk : Ω → ι → ℝ) (β : ℝ) (k : ℕ) (w : Ω → ℝ)
    (hN : 0 < Fintype.card ι) (hk : k ≤ Fintype.card ι)
    (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hgood : ∀ ω i, x ω i ≤ threshold ω i → risk ω i ≤ β)
    (target : ι)
    (hsymmetry : ∀ i, ∃ e : Ω ≃ Ω, (∀ ω, w (e ω) = w ω) ∧
      (∀ ω, threshold (e ω) i < x (e ω) i ↔ threshold ω target < x ω target)) :
    (∑ ω, if β < risk ω target then w ω else 0) ≤
      ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  apply finite_conservative_risk_bound x threshold risk β k w
    (∑ ω, if threshold ω target < x ω target then w ω else 0) hN hk hw hnorm horder
  · exact equal_marginals_of_symmetry x threshold w target hsymmetry
  · exact hgood

/-- The rank bound on an arbitrary probability space. The equal marginal
    event probabilities are an explicit assumption, as is measurability. -/
theorem general_equal_marginal_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (x threshold : Ω → ι → ℝ) (k : ℕ) (p : ℝ)
    (hN : 0 < Fintype.card ι) (hk : k ≤ Fintype.card ι)
    (horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hmeas : ∀ i, MeasurableSet {ω | threshold ω i < x ω i})
    (hequal : ∀ i, μ.real {ω | threshold ω i < x ω i} = p) :
    p ≤ ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  let A : ι → Set Ω := fun i => {ω | threshold ω i < x ω i}
  let f : ι → Ω → ℝ := fun i => (A i).indicator (fun _ => (1 : ℝ))
  have hf : ∀ i, MeasureTheory.Integrable (f i) μ := by
    intro i
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator (hmeas i)
  have hcount : ∀ ω, (∑ i, f i ω) ≤ ((Fintype.card ι - k : ℕ) : ℝ) := by
    intro ω
    have hc : (Finset.univ.filter (fun i => threshold ω i < x ω i)).card ≤ Fintype.card ι - k := by
      rcases count_threshold_exceedances (x ω) (threshold ω) k (horder ω) with h | h <;> omega
    have hc' : ((Finset.univ.filter (fun i => threshold ω i < x ω i)).card : ℝ) ≤
        ((Fintype.card ι - k : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [f, A, Set.indicator_apply, Finset.sum_boole] using hc'
  have hint : MeasureTheory.Integrable (fun ω => ∑ i, f i ω) μ := by
    exact MeasureTheory.integrable_finset_sum _ (fun i _ => hf i)
  have hI := MeasureTheory.integral_mono hint
      (MeasureTheory.integrable_const (((Fintype.card ι - k : ℕ) : ℝ))) hcount
  have hleft : (∫ ω, ∑ i, f i ω ∂μ) = (Fintype.card ι : ℝ) * p := by
    rw [MeasureTheory.integral_finset_sum _ (fun i _ => hf i)]
    have hfi : ∀ i, (∫ ω, f i ω ∂μ) = p := by
      intro i
      calc
        (∫ ω, f i ω ∂μ) = μ.real {ω | threshold ω i < x ω i} := by
          simpa [f, A] using (MeasureTheory.integral_indicator_one (μ := μ) (hmeas i))
        _ = p := hequal i
    simp [hfi, mul_comm]
  rw [hleft] at hI
  have hright : (∫ _ω, (((Fintype.card ι - k : ℕ) : ℝ)) ∂μ) =
      (((Fintype.card ι - k : ℕ) : ℝ)) := by
    simp [MeasureTheory.integral_const]
  rw [hright] at hI
  have hNreal : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  apply (le_div_iff₀ hNreal).2
  nlinarith

/-- General probability-space conservative-risk corollary. Equal marginals,
    the threshold rank condition and risk domination remain hypotheses. -/
theorem general_conservative_risk_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (x threshold risk : Ω → ι → ℝ) (β : ℝ) (k : ℕ) (p : ℝ)
    (hN : 0 < Fintype.card ι) (hk : k ≤ Fintype.card ι)
    (horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hmeas : ∀ i, MeasurableSet {ω | threshold ω i < x ω i})
    (hequal : ∀ i, μ.real {ω | threshold ω i < x ω i} = p)
    (hgood : ∀ ω i, x ω i ≤ threshold ω i → risk ω i ≤ β)
    (target : ι) :
    μ.real {ω | β < risk ω target} ≤
      ((Fintype.card ι - k : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  have hsub : {ω | β < risk ω target} ⊆ {ω | threshold ω target < x ω target} := by
    intro ω hbad
    change β < risk ω target at hbad
    change threshold ω target < x ω target
    by_contra h
    have hs := hgood ω target (le_of_not_gt h)
    linarith
  calc
    μ.real {ω | β < risk ω target} ≤ μ.real {ω | threshold ω target < x ω target} :=
      MeasureTheory.measureReal_mono hsub
    _ = p := hequal target
    _ ≤ _ := general_equal_marginal_bound μ x threshold k p hN hk horder hmeas hequal

/-- Conversion from the ceiling index to the numerical risk level used in
    Proposition 2, assuming the index is attainable among the source tasks. -/
theorem ceiling_fraction_bound (N : ℕ) (δ : ℝ) (hN : 0 < N)
    (hk : ⌈(1 - δ) * N⌉₊ ≤ N) :
    ((N - ⌈(1 - δ) * N⌉₊ : ℕ) : ℝ) / (N : ℝ) ≤ δ := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hceil : (1 - δ) * (N : ℝ) ≤ (⌈(1 - δ) * N⌉₊ : ℝ) := Nat.le_ceil _
  have hsub : ((N - ⌈(1 - δ) * N⌉₊ : ℕ) : ℝ) = (N : ℝ) - (⌈(1 - δ) * N⌉₊ : ℝ) := by
    exact Nat.cast_sub hk
  apply (div_le_iff₀ hNreal).2
  rw [hsub]
  nlinarith

/-- General-space guarantee in the paper's `1-δ` form, conditional on the
    measurable equal-marginal rank events and risk-domination property. -/
theorem general_conservative_success_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (x threshold risk : Ω → ι → ℝ) (β δ : ℝ) (p : ℝ)
    (hN : 0 < Fintype.card ι)
    (hk : ⌈(1 - δ) * Fintype.card ι⌉₊ ≤ Fintype.card ι)
    (horder : ∀ ω i, ⌈(1 - δ) * Fintype.card ι⌉₊ ≤
      ((Finset.univ.erase i).filter (fun j => x ω j ≤ threshold ω i)).card)
    (hmeas : ∀ i, MeasurableSet {ω | threshold ω i < x ω i})
    (hequal : ∀ i, μ.real {ω | threshold ω i < x ω i} = p)
    (hgood : ∀ ω i, x ω i ≤ threshold ω i → risk ω i ≤ β)
    (target : ι) (hrisk : MeasurableSet {ω | β < risk ω target}) :
    1 - δ ≤ μ.real {ω | risk ω target ≤ β} := by
  have hb := general_conservative_risk_bound μ x threshold risk β
    ⌈(1 - δ) * Fintype.card ι⌉₊ p hN hk horder hmeas hequal hgood target
  have hc := ceiling_fraction_bound (Fintype.card ι) δ hN hk
  have hcompl : μ.real {ω | risk ω target ≤ β} = 1 - μ.real {ω | β < risk ω target} := by
    have hs : {ω | risk ω target ≤ β} = {ω | β < risk ω target}ᶜ := by ext ω; simp
    rw [hs, MeasureTheory.probReal_compl_eq_one_sub hrisk]
  rw [hcompl]
  linarith

/-- Exchangeability of a random score vector and equivariance of a
    leave-one-out threshold imply equal marginal threshold-failure events. -/
theorem exchangeable_rank_equal_marginals {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    (x : Ω → ι → ℝ) (τ : (ι → ℝ) → ι → ℝ) (target : ι)
    (hexch : ∀ i, ProbabilityTheory.IdentDistrib x
      (fun ω j => x ω ((Equiv.swap i target) j)) μ μ)
    (hequiv : ∀ (v : ι → ℝ) i,
      τ (fun j => v ((Equiv.swap i target) j)) i = τ v target)
    (hmeas : ∀ i, MeasurableSet {v : ι → ℝ | τ v i < v i}) :
    ∀ i, μ.real {ω | τ (x ω) i < x ω i} =
      μ.real {ω | τ (x ω) target < x ω target} := by
  intro i
  have h := (hexch i).measure_mem_eq (hmeas i)
  have hset : (fun ω j => x ω ((Equiv.swap i target) j)) ⁻¹'
      {v : ι → ℝ | τ v i < v i} = {ω | τ (x ω) target < x ω target} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [hequiv]
    simp
  rw [hset] at h
  exact congrArg ENNReal.toReal h

/-- Combining exchangeability, an equivariant rank threshold, and monotone
    risk domination yields the desired task-level success bound. This is an
    abstract threshold theorem: a concrete order-statistic implementation and
    the fit/calibration probability model still need instantiation. -/
theorem exchangeable_abstract_success {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (x : Ω → ι → ℝ) (τ : (ι → ℝ) → ι → ℝ) (risk : Ω → ι → ℝ)
    (β δ : ℝ) (target : ι)
    (hN : 0 < Fintype.card ι)
    (hk : ⌈(1 - δ) * Fintype.card ι⌉₊ ≤ Fintype.card ι)
    (hexch : ∀ i, ProbabilityTheory.IdentDistrib x
      (fun ω j => x ω ((Equiv.swap i target) j)) μ μ)
    (hequiv : ∀ (v : ι → ℝ) i,
      τ (fun j => v ((Equiv.swap i target) j)) i = τ v target)
    (hset : ∀ i, MeasurableSet {v : ι → ℝ | τ v i < v i})
    (hmeas : ∀ i, MeasurableSet {ω | τ (x ω) i < x ω i})
    (horder : ∀ ω i, ⌈(1 - δ) * Fintype.card ι⌉₊ ≤
      ((Finset.univ.erase i).filter (fun j => x ω j ≤ τ (x ω) i)).card)
    (hgood : ∀ ω i, x ω i ≤ τ (x ω) i → risk ω i ≤ β)
    (hrisk : MeasurableSet {ω | β < risk ω target}) :
    1 - δ ≤ μ.real {ω | risk ω target ≤ β} := by
  apply general_conservative_success_bound μ x (fun ω i => τ (x ω) i) risk β δ
    (μ.real {ω | τ (x ω) target < x ω target}) hN hk horder hmeas
  · exact exchangeable_rank_equal_marginals μ x τ target hexch hequiv hset
  · exact hgood
  · exact hrisk

/-- If a required constant controls the risk and the risk decreases as the
    threshold constant rises, every larger constant also controls the risk. -/
theorem controlled_risk_of_antitone {T : Type*} (risk : T → ℝ → ℝ)
    (required : T → ℝ) (β : ℝ)
    (hmono : ∀ t, Antitone (risk t))
    (hrequired : ∀ t, risk t (required t) ≤ β)
    (t : T) (c : ℝ) (hle : required t ≤ c) : risk t c ≤ β := by
  exact le_trans (hmono t hle) (hrequired t)

#print axioms influence_second_moment
#print axioms influence_square
#print axioms moment_polynomial
#print axioms count_threshold_exceedances
#print axioms uniform_target_exceedance_bound
#print axioms finite_equal_marginal_bound
#print axioms equal_marginals_of_symmetry
#print axioms finite_conservative_risk_bound
#print axioms finite_symmetric_conservative_risk
#print axioms general_equal_marginal_bound
#print axioms general_conservative_risk_bound
#print axioms ceiling_fraction_bound
#print axioms general_conservative_success_bound
#print axioms exchangeable_rank_equal_marginals
#print axioms exchangeable_abstract_success
#print axioms controlled_risk_of_antitone

end TailTransfer
