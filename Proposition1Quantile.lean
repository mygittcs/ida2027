import Proposition1
import OrderStatistic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

namespace TailTransfer

noncomputable def empiricalOrderQuantile {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (n k : ℕ) (hk : k ≤ n) (ω : Ω) : ℝ :=
  kthValue (fun i => Z i ω) (Finset.range n) k (by simpa using hk)

/-- A continuous monotone function's nontrivial sublevel set is a closed
    half-line, even if the function has flat intervals. -/
theorem continuous_monotone_sublevel_halfline (f : ℝ → ℝ) (hf : Continuous f)
    (hm : Monotone f) (t a b : ℝ) (ha : f a < t) (hb : t < f b) :
    ∃ q, f q = t ∧ {x | f x ≤ t} = Set.Iic q := by
  let S : Set ℝ := {x | f x ≤ t}
  have hne : S.Nonempty := ⟨a, le_of_lt ha⟩
  have hbd : BddAbove S := by
    refine ⟨b, ?_⟩
    intro x hx
    by_contra hn
    have hbx : b ≤ x := le_of_not_ge hn
    have hfx := hm hbx
    change f x ≤ t at hx
    linarith
  have hclosed : IsClosed S := isClosed_le hf continuous_const
  let q : ℝ := sSup S
  have hq : f q ≤ t := hclosed.csSup_mem hne hbd
  have ht : t ≤ f q := by
    have hab : a ≤ b := by
      by_contra h
      have := hm (le_of_lt (lt_of_not_ge h))
      linarith
    have hmem : t ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf.continuousOn hmem
    have hxS : x ∈ S := by change f x ≤ t; rw [hfx]
    have hxq : x ≤ q := le_csSup hbd hxS
    rw [← hfx]
    exact hm hxq
  refine ⟨q, le_antisymm hq ht, ?_⟩
  ext x
  constructor
  · intro hx
    exact le_csSup hbd hx
  · intro hx
    exact (hm hx).trans hq

/-- Probability-integral transform on the interior of [0,1].  Continuity
    suffices; strict monotonicity and a positive density are not required. -/
theorem cdf_of_cdf_transform_interior (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hc : Continuous (fun x => ProbabilityTheory.cdf ν x)) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ProbabilityTheory.cdf (ν.map (ProbabilityTheory.cdf ν)) t = t := by
  let F : ℝ → ℝ := ProbabilityTheory.cdf ν
  have hm : Monotone F := ProbabilityTheory.monotone_cdf ν
  have hF : Measurable F := hm.measurable
  haveI : IsProbabilityMeasure (ν.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot ν).eventually
    (eventually_lt_nhds ht0)).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop ν).eventually
    (eventually_gt_nhds ht1)).exists
  obtain ⟨q, hq, hset⟩ := continuous_monotone_sublevel_halfline F hc hm t a b ha hb
  calc
    ProbabilityTheory.cdf (ν.map (ProbabilityTheory.cdf ν)) t = (ν.map F).real (Set.Iic t) :=
      ProbabilityTheory.cdf_eq_real _ _
    _ = ν.real {x | F x ≤ t} := by
      unfold Measure.real
      rw [Measure.map_apply_of_aemeasurable hF.aemeasurable measurableSet_Iic]
      rfl
    _ = ν.real (Set.Iic q) := by rw [hset]
    _ = F q := (ProbabilityTheory.cdf_eq_real ν q).symm
    _ = t := hq

/-- Applying the common CDF to an i.i.d. score sequence preserves independence
    and identical distributions. -/
theorem cdf_transform_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    let F := ProbabilityTheory.cdf (μ.map (Z 0))
    iIndepFun (fun i ω => F (Z i ω)) μ ∧
      ∀ i, IdentDistrib (fun ω => F (Z i ω)) (fun ω => F (Z 0 ω)) μ μ := by
  let F := ProbabilityTheory.cdf (μ.map (Z 0))
  have hF : Measurable F := (ProbabilityTheory.monotone_cdf _).measurable
  exact ⟨hindep.comp (fun _ => F) (fun _ => hF), fun i => (hident i).comp hF⟩

/-- The concrete transformed scores have uniform CDF on the open unit interval. -/
theorem score_cdf_transform_interior {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map Z) x))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ProbabilityTheory.cdf (μ.map (fun ω => ProbabilityTheory.cdf (μ.map Z) (Z ω))) t = t := by
  let ν := μ.map Z
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hF : Measurable (ProbabilityTheory.cdf ν) := (ProbabilityTheory.monotone_cdf ν).measurable
  have hm := Measure.map_map (μ := μ) hF hZ
  change ProbabilityTheory.cdf (μ.map ((ProbabilityTheory.cdf ν) ∘ Z)) t = t
  rw [← hm]
  exact cdf_of_cdf_transform_interior ν hc t ht0 ht1

/-- The transformed score CDF is continuous at every interior target. -/
theorem score_cdf_transform_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map Z) x))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt (fun t => ProbabilityTheory.cdf
      (μ.map (fun ω => ProbabilityTheory.cdf (μ.map Z) (Z ω))) t) p := by
  apply ContinuousAt.congr_of_eventuallyEq continuousAt_id
  filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
  exact score_cdf_transform_interior μ Z hZ hc t ht.1 ht.2

#print axioms score_cdf_transform_continuousAt
#print axioms cdf_transform_iid
#print axioms score_cdf_transform_interior
#print axioms continuous_monotone_sublevel_halfline
#print axioms cdf_of_cdf_transform_interior

/-- A linearly interpolated sample quantile lies between its adjacent order
    statistics, and so does its image under any nondecreasing CDF. -/
theorem interpolated_order_cdf_bounds {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) (Z : ℕ → Ω → ℝ) (n k : ℕ)
    (hk : k ≤ n) (hk1 : k + 1 ≤ n) (hkpos : 0 < k) (ω : Ω)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let a := empiricalOrderQuantile Z n k hk ω
    let b := empiricalOrderQuantile Z n (k + 1) hk1 ω
    ProbabilityTheory.cdf ν a ≤ ProbabilityTheory.cdf ν ((1 - w) * a + w * b) ∧
    ProbabilityTheory.cdf ν ((1 - w) * a + w * b) ≤ ProbabilityTheory.cdf ν b := by
  dsimp only
  have hab : empiricalOrderQuantile Z n k hk ω ≤ empiricalOrderQuantile Z n (k + 1) hk1 ω := by
    exact kthValue_mono_rank (fun i => Z i ω) (Finset.range n) k (k + 1)
      (by simpa using hk) (by simpa using hk1) hkpos (by omega) (by omega)
  have hleft : empiricalOrderQuantile Z n k hk ω ≤
      (1 - w) * empiricalOrderQuantile Z n k hk ω + w * empiricalOrderQuantile Z n (k + 1) hk1 ω := by
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hab)]
  have hright : (1 - w) * empiricalOrderQuantile Z n k hk ω + w * empiricalOrderQuantile Z n (k + 1) hk1 ω ≤
      empiricalOrderQuantile Z n (k + 1) hk1 ω := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hab)]
  exact ⟨ProbabilityTheory.monotone_cdf ν hleft, ProbabilityTheory.monotone_cdf ν hright⟩

/-- The score CDF maps the empirical order quantile to the corresponding
    order statistic of the transformed observations, even with ties. -/
theorem cdf_empirical_order_quantile {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) (Z : ℕ → Ω → ℝ) (n k : ℕ) (hk : k ≤ n) (hkpos : 0 < k) (ω : Ω) :
    ProbabilityTheory.cdf ν (empiricalOrderQuantile Z n k hk ω) =
      kthValue (fun i => ProbabilityTheory.cdf ν (Z i ω)) (Finset.range n) k
        (by simpa using hk) := by
  exact (kthValue_monotone_transform (fun i => Z i ω) (Finset.range n) k
    (by simpa using hk) hkpos (ProbabilityTheory.cdf ν) (ProbabilityTheory.monotone_cdf ν)).symm

/-- The false-alarm rate of an empirical order quantile equals one minus
    the same order statistic after applying the score CDF. -/
theorem empirical_order_quantile_false_alarm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hZ : AEMeasurable (Z 0) μ) (n k : ℕ) (hk : k ≤ n) (hkpos : 0 < k) (ω : Ω) :
    μ.real {ω' | empiricalOrderQuantile Z n k hk ω < Z 0 ω'} =
      1 - kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
        (Finset.range n) k (by simpa using hk) := by
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ
  rw [score_false_alarm_eq_survival μ (Z 0) hZ,
    score_survival_eq_one_sub_cdf ν,
    cdf_empirical_order_quantile ν Z n k hk hkpos ω]

/-- The event for the scaled order statistic is exactly the event that
    enough observations fall below the corresponding moving boundary. -/
theorem scaled_order_statistic_event_iff_count {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) (hkpos : 0 < k)
    (p x w : ℝ) (hw : 0 < w) :
    w * (kthValue u s k hk - p) ≤ x ↔
      k ≤ (s.filter (fun i => u i ≤ p + x / w)).card := by
  rw [← kthValue_le_iff u s k hk hkpos]
  constructor
  · intro h
    have hx : kthValue u s k hk - p ≤ x / w := (le_div_iff₀ hw).2 (by simpa [mul_comm] using h)
    linarith
  · intro h
    have hx : kthValue u s k hk - p ≤ x / w := by linarith
    have hy := (le_div_iff₀ hw).1 hx
    simpa [mul_comm] using hy

/-- Counting values below a boundary agrees with summing their indicator
    functions. -/
theorem boundary_indicator_sum_eq_count {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (s : Finset ι) (a : ℝ) :
    (∑ i ∈ s, (Set.Iic a).indicator (fun _ => (1 : ℝ)) (u i)) =
      ((s.filter (fun i => u i ≤ a)).card : ℝ) := by
  classical
  simp [Set.indicator, Finset.sum_ite, Finset.filter_filter, Finset.sum_const_zero]

/-- Exact bridge from an order-statistic event to a centered count event.
    The subtraction of one accounts for integer ranks without discarding ties. -/
theorem scaled_order_event_iff_centered_count {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (s : Finset ι) (k : ℕ) (hk : k ≤ s.card) (hkp : 0 < k)
    (p x w : ℝ) (hw : 0 < w) :
    w * (kthValue u s k hk - p) ≤ x ↔
      w⁻¹ * ((s.filter (fun i => u i ≤ p + x / w)).card -
        (s.card : ℝ) * (p + x / w)) >
      w⁻¹ * ((k : ℝ) - 1 - (s.card : ℝ) * (p + x / w)) := by
  rw [scaled_order_statistic_event_iff_count u s k hk hkp p x w hw]
  change k ≤ (s.filter (fun i => u i ≤ p + x / w)).card ↔
    w⁻¹ * ((k : ℝ) - 1 - (s.card : ℝ) * (p + x / w)) <
      w⁻¹ * ((s.filter (fun i => u i ≤ p + x / w)).card -
        (s.card : ℝ) * (p + x / w))
  rw [mul_lt_mul_iff_of_pos_left (inv_pos.mpr hw)]
  have hn : k - 1 < (s.filter (fun i => u i ≤ p + x / w)).card ↔
      k ≤ (s.filter (fun i => u i ≤ p + x / w)).card := by omega
  have hr : ((k - 1 : ℕ) : ℝ) < ((s.filter (fun i => u i ≤ p + x / w)).card : ℝ) ↔
      k ≤ (s.filter (fun i => u i ≤ p + x / w)).card := by exact_mod_cast hn
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hkcast] at hr
  constructor <;> intro h
  · have h' := hr.mpr h
    linarith
  · apply hr.mp
    linarith

#print axioms scaled_order_event_iff_centered_count

/-- A zero-or-one random variable with mean p has variance p(1-p). -/
theorem binary_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (p : ℝ)
    (hX : MemLp X 2 μ) (hb : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    (hp : (∫ ω, X ω ∂μ) = p) : Var[X; μ] = p * (1 - p) := by
  have hs : (∫ ω, X ω ^ 2 ∂μ) = p := by
    calc
      (∫ ω, X ω ^ 2 ∂μ) = ∫ ω, X ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hb] with ω h
        rcases h with h | h <;> simp [h]
      _ = p := hp
  rw [variance_eq_sub hX]
  simp only [Pi.pow_apply, hp, hs]
  ring

/-- Variance of a root-n normalized independent binary count. -/
theorem normalized_binary_count_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ)
    (hX : MemLp (X 0) 2 μ) (hb : ∀ᵐ ω ∂μ, X 0 ω = 0 ∨ X 0 ω = 1)
    (hp : (∫ ω, X 0 ω ∂μ) = p)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hn : n ≠ 0) :
    Var[fun ω => (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, X i ω) - n * p); μ] = p * (1 - p) := by
  have hm : ∀ i, MemLp (X i) 2 μ := fun i => (hident i).memLp_iff.mpr hX
  have hv : Var[X 0; μ] = p * (1 - p) := binary_variance μ (X 0) p hX hb hp
  have hs : MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 μ :=
    memLp_finset_sum _ (fun i _ => hm i)
  have hsum : Var[fun ω => ∑ i ∈ Finset.range n, X i ω; μ] = (n : ℝ) * (p * (1 - p)) := by
    have h := IndepFun.variance_sum (μ := μ) (s := Finset.range n)
      (fun i _ => hm i) (fun _ _ _ _ hij => hindep.indepFun hij)
    have heq : (fun ω => ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
      funext ω
      simp
    rw [heq, h]
    simp only [(hident _).variance_eq, hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [variance_const_mul, variance_sub_const hs.1, hsum]
  have hr : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [inv_pow, hsq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- The centered normalized binary count has mean zero. -/
theorem normalized_binary_count_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ)
    (hX : MemLp (X 0) 2 μ) (hp : (∫ ω, X 0 ω ∂μ) = p)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    (∫ ω, (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, X i ω) - n * p) ∂μ) = 0 := by
  have hm : ∀ i, MemLp (X i) 2 μ := fun i => (hident i).memLp_iff.mpr hX
  have hs : Integrable (fun ω => ∑ i ∈ Finset.range n, X i ω) μ :=
    (memLp_finset_sum _ (fun i _ => hm i)).integrable (by norm_num)
  rw [integral_const_mul, integral_sub hs (integrable_const _),
    integral_finset_sum _ (fun i _ => (hm i).integrable (by norm_num))]
  simp [fun i => (hident i).integral_eq, hp]

/-- Vanishing variance forces centered random variables to converge to zero
    in probability. This is used for counts in a shrinking score interval. -/
theorem centered_variance_zero_implies_probability_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 μ) (hmean : ∀ n, (∫ ω, X n ω ∂μ) = 0)
    (hvar : Tendsto (fun n => Var[X n; μ]) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hbound : Tendsto (fun n => ENNReal.ofReal (Var[X n; μ] / ε ^ 2)) atTop (𝓝 0) := by
    have ht := hvar.div_const (ε ^ 2)
    simpa using ENNReal.tendsto_ofReal ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
  · intro n
    exact zero_le _
  · intro n
    have h := meas_ge_le_variance_div_sq (hX n) hε
    simpa [hmean n, Real.norm_eq_abs] using h

/-- Root-n fluctuations of independent binary counts vanish when the
    event probability tends to zero.  Rows may use different events. -/
theorem shrinking_binary_count_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ) (p : ℕ → ℝ)
    (hX : ∀ n, MemLp (X n 0) 2 μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, X n 0 ω = 0 ∨ X n 0 ω = 1)
    (hp : ∀ n, (∫ ω, X n 0 ω ∂μ) = p n)
    (hindep : ∀ n, iIndepFun (X n) μ)
    (hident : ∀ n i, IdentDistrib (X n i) (X n 0) μ μ)
    (hpt : Tendsto p atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      ((∑ i ∈ Finset.range n, X n i ω) - n * p n)) atTop 0 := by
  let T : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, X n i ω) - n * p n)
  have hm : ∀ n, MemLp (T n) 2 μ := by
    intro n
    have hs : MemLp (fun ω => ∑ i ∈ Finset.range n, X n i ω) 2 μ :=
      memLp_finset_sum _ (fun i _ => (hident n i).memLp_iff.mpr (hX n))
    exact (hs.sub (memLp_const _)).const_mul _
  have hmean : ∀ n, (∫ ω, T n ω ∂μ) = 0 := fun n =>
    normalized_binary_count_mean μ (X n) (p n) n (hX n) (hp n) (hident n)
  have hvt : Tendsto (fun n => p n * (1 - p n)) atTop (𝓝 0) := by
    have hh := hpt.mul ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hpt)
    simpa using hh
  have hv : Tendsto (fun n => Var[T n; μ]) atTop (𝓝 0) := by
    apply hvt.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (normalized_binary_count_variance μ (X n) (p n) n (hX n) (hb n)
      (hp n) (hindep n) (hident n) (Nat.ne_of_gt hn)).symm
  exact centered_variance_zero_implies_probability_zero μ T hm hmean hv

/-- The empirical count at a fixed boundary satisfies the Bernoulli CLT.
    This is the count-side limit needed in the empirical-quantile argument. -/
theorem empirical_binary_count_central_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ)
    (hX : MemLp (X 0) 2 μ)
    (hbinary : ∀ᵐ ω ∂μ, X 0 ω = 0 ∨ X 0 ω = 1)
    (hmean : (∫ ω, X 0 ω ∂μ) = p)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (sampleAverage X n ω - p))
      atTop Y (fun _ => μ) μ' := by
  have hsq : (∫ ω, X 0 ω ^ 2 ∂μ) = p := by
    calc
      (∫ ω, X 0 ω ^ 2 ∂μ) = ∫ ω, X 0 ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hbinary] with ω h
        rcases h with h | h <;> simp [h]
      _ = p := hmean
  have hv : Var[X 0; μ] = p * (1 - p) := by
    rw [variance_eq_sub hX]
    simp only [Pi.pow_apply, hmean, hsq]
    ring
  have hy : HasLaw Y (gaussianReal 0 (Var[X 0; μ]).toNNReal) μ' := by
    rw [hv]
    exact hY
  have hc := sample_average_central_limit μ μ' X Y hX hindep hident hy
  simpa [hmean] using hc

/-- Counts in a sequence of increasingly rare measurable sets have
    negligible centered root-n fluctuations. -/
theorem shrinking_set_count_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ℕ → Ω → ℝ) (B : ℕ → Set ℝ)
    (hU : ∀ i, Measurable (U i)) (hB : ∀ n, MeasurableSet (B n))
    (hindep : iIndepFun U μ) (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hp : Tendsto (fun n => μ.real {ω | U 0 ω ∈ B n}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      ((∑ i ∈ Finset.range n, (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) -
        n * μ.real {ω' | U 0 ω' ∈ B n})) atTop 0 := by
  let X : ℕ → ℕ → Ω → ℝ := fun n i ω => (B n).indicator (fun _ => (1 : ℝ)) (U i ω)
  let p : ℕ → ℝ := fun n => μ.real {ω | U 0 ω ∈ B n}
  have hm (n : ℕ) : Measurable ((B n).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (hB n)
  have hE (n : ℕ) : MeasurableSet {ω | U 0 ω ∈ B n} := (hB n).preimage (hU 0)
  have heq (n : ℕ) : X n 0 = {ω | U 0 ω ∈ B n}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : U 0 ω ∈ B n <;> simp [X, h]
  have hX : ∀ n, MemLp (X n 0) 2 μ := by
    intro n
    rw [heq n]
    exact MemLp.indicator (hE n) (memLp_const 1)
  have hb : ∀ n, ∀ᵐ ω ∂μ, X n 0 ω = 0 ∨ X n 0 ω = 1 := by
    intro n
    apply ae_of_all
    intro ω
    by_cases h : U 0 ω ∈ B n <;> simp [X, h]
  have hmean : ∀ n, (∫ ω, X n 0 ω ∂μ) = p n := by
    intro n
    rw [heq n]
    exact integral_indicator_one (hE n)
  have hi : ∀ n, iIndepFun (X n) μ := fun n => hindep.comp (fun _ => _) (fun _ => hm n)
  have hid : ∀ n i, IdentDistrib (X n i) (X n 0) μ μ :=
    fun n i => (hident i).comp (hm n)
  exact shrinking_binary_count_vanishes μ X p hX hb hmean hi hid hp

/-- The probability of an interval between p and a boundary tending to p
    vanishes when the score CDF is continuous at p. -/
theorem shrinking_interval_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (hU : AEMeasurable U μ)
    (p : ℝ) (y : ℕ → ℝ) (hy : Tendsto y atTop (𝓝 p))
    (hcdf : ContinuousAt (fun x => ProbabilityTheory.cdf (μ.map U) x) p) :
    Tendsto (fun n => μ.real {ω | U ω ∈ Set.Ioc (min p (y n)) (max p (y n))})
      atTop (𝓝 0) := by
  let ν := μ.map U
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hU
  have hint (a b : ℝ) (hab : a ≤ b) :
      ν.real (Set.Ioc a b) = ProbabilityTheory.cdf ν b - ProbabilityTheory.cdf ν a := by
    rw [← Set.Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic]
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  have hmin : Tendsto (fun n => min p (y n)) atTop (𝓝 p) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).min hy
    simpa using h
  have hmax : Tendsto (fun n => max p (y n)) atTop (𝓝 p) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).max hy
    simpa using h
  have hdiff := (hcdf.tendsto.comp hmax).sub (hcdf.tendsto.comp hmin)
  have heq (n : ℕ) : μ.real {ω | U ω ∈ Set.Ioc (min p (y n)) (max p (y n))} =
      ProbabilityTheory.cdf ν (max p (y n)) - ProbabilityTheory.cdf ν (min p (y n)) := by
    calc
      μ.real (U ⁻¹' Set.Ioc (min p (y n)) (max p (y n))) =
          ν.real (Set.Ioc (min p (y n)) (max p (y n))) := by
        unfold Measure.real
        rw [Measure.map_apply_of_aemeasurable hU measurableSet_Ioc]
      _ = _ := hint _ _ min_le_max
  simp only [Function.comp_apply, sub_self] at hdiff
  simpa only [heq] using hdiff

/-- An indicator of a score falling below a fixed boundary. -/
noncomputable def thresholdIndicator {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ)
    (i : ℕ) (ω : Ω) : ℝ := (Set.Iic p).indicator (fun _ => (1 : ℝ)) (U i ω)

/-- Independent identically distributed scores give a central limit theorem
    for the observed fraction below any fixed boundary. -/
theorem empirical_boundary_count_central_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ)
    (hU : ∀ i, Measurable (U i))
    (hindep : iIndepFun U μ) (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0
      ((μ.real {ω | U 0 ω ≤ p}) * (1 - μ.real {ω | U 0 ω ≤ p})).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n *
        (sampleAverage (thresholdIndicator U p) n ω - μ.real {ω' | U 0 ω' ≤ p}))
      atTop Y (fun _ => μ) μ' := by
  let B := thresholdIndicator U p
  let E : Set Ω := {ω | U 0 ω ≤ p}
  have hE : MeasurableSet E := measurableSet_Iic.preimage (hU 0)
  have heq : B 0 = E.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : U 0 ω ≤ p <;> simp [B, E, thresholdIndicator, h]
  have hbmem : MemLp (B 0) 2 μ := by
    rw [heq]
    exact MemLp.indicator hE (memLp_const 1)
  have hb : ∀ᵐ ω ∂μ, B 0 ω = 0 ∨ B 0 ω = 1 := by
    apply ae_of_all
    intro ω
    by_cases h : U 0 ω ≤ p <;> simp [B, thresholdIndicator, h]
  have hmean : (∫ ω, B 0 ω ∂μ) = μ.real E := by
    rw [heq]
    exact integral_indicator_one hE
  have hm : Measurable ((Set.Iic p).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iic
  have hi : iIndepFun B μ := hindep.comp (fun _ => _) (fun _ => hm)
  have hid : ∀ i, IdentDistrib (B i) (B 0) μ μ := fun i => (hident i).comp hm
  exact empirical_binary_count_central_limit μ μ' B Y (μ.real E) hbmem hb hmean hi hid hY

/-- A boundary moving down to a fixed point from above has the same
    root-n centered count limit as the fixed boundary. -/
theorem moving_boundary_count_central_limit_above {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U μ)
    (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hy : Tendsto y atTop (𝓝 p)) (hpy : ∀ n, p ≤ y n)
    (hcdf : ContinuousAt (fun x => ProbabilityTheory.cdf (μ.map (U 0)) x) p)
    (hY : HasLaw Y (gaussianReal 0
      ((μ.real {ω | U 0 ω ≤ p}) * (1 - μ.real {ω | U 0 ω ≤ p})).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * (μ.real {ω' | U 0 ω' ≤ p} + μ.real {ω' | U 0 ω' ∈ Set.Ioc p (y n)})))
      atTop Y (fun _ => μ) μ' := by
  let B : ℕ → Set ℝ := fun n => Set.Ioc p (y n)
  let P : ℝ := μ.real {ω | U 0 ω ≤ p}
  let X : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, thresholdIndicator U p i ω) - n * P)
  let R : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) -
      n * μ.real {ω' | U 0 ω' ∈ B n})
  have hsmall : Tendsto (fun n => μ.real {ω | U 0 ω ∈ B n}) atTop (𝓝 0) := by
    have h := shrinking_interval_probability μ (U 0) (hU 0).aemeasurable p y hy hcdf
    simpa [B, min_eq_left (hpy _), max_eq_right (hpy _)] using h
  have hr : TendstoInMeasure μ R atTop 0 :=
    shrinking_set_count_vanishes μ U B hU (fun _ => measurableSet_Ioc) hindep hident hsmall
  have hrm : ∀ n, AEMeasurable (R n) μ := by
    intro n
    have hi : ∀ i, Measurable (fun ω => (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) :=
      fun i => (measurable_const.indicator measurableSet_Ioc).comp (hU i)
    exact (((Finset.aemeasurable_fun_sum _ (fun i _ => (hi i).aemeasurable)).sub_const _).const_mul _)
  have hf0 := empirical_boundary_count_central_limit μ μ' U Y p hU hindep hident hY
  have hf : TendstoInDistribution X atTop Y (fun _ => μ) μ' := by
    apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) hf0
    intro n
    apply Filter.EventuallyEq.of_eq
    funext ω
    exact sqrt_mean_normalization n _ P
  have hs := hf.add_of_tendstoInMeasure_const (c := (0 : ℝ)) hr hrm
  have hs' : TendstoInDistribution (fun n ω => X n ω + R n ω) atTop Y (fun _ => μ) μ' := by
    simpa using hs
  convert hs' using 1
  funext n ω
  have heach (i : ℕ) :
      (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω) =
        thresholdIndicator U p i ω + (B n).indicator (fun _ => (1 : ℝ)) (U i ω) := by
    by_cases h1 : U i ω ≤ p
    · have h2 : U i ω ≤ y n := le_trans h1 (hpy n)
      simp [thresholdIndicator, B, h1, h2, not_lt_of_ge h1]
    · by_cases h2 : U i ω ≤ y n
      · have h3 : p < U i ω := lt_of_not_ge h1
        simp [thresholdIndicator, B, h1, h2, h3]
      · simp [thresholdIndicator, B, h1, h2]
  have hsum : (∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) =
      (∑ i ∈ Finset.range n, thresholdIndicator U p i ω) +
      (∑ i ∈ Finset.range n, (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => heach i)
  simp only [X, R, B, P]
  rw [hsum]
  ring

/-- A boundary moving up to a fixed point from below has the same
    root-n centered count limit as the fixed boundary. -/
theorem moving_boundary_count_central_limit_below {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U μ)
    (hident : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hy : Tendsto y atTop (𝓝 p)) (hyp : ∀ n, y n ≤ p)
    (hcdf : ContinuousAt (fun x => ProbabilityTheory.cdf (μ.map (U 0)) x) p)
    (hY : HasLaw Y (gaussianReal 0
      ((μ.real {ω | U 0 ω ≤ p}) * (1 - μ.real {ω | U 0 ω ≤ p})).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * (μ.real {ω' | U 0 ω' ≤ p} - μ.real {ω' | U 0 ω' ∈ Set.Ioc (y n) p})))
      atTop Y (fun _ => μ) μ' := by
  let B : ℕ → Set ℝ := fun n => Set.Ioc (y n) p
  let P : ℝ := μ.real {ω | U 0 ω ≤ p}
  let X : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, thresholdIndicator U p i ω) - n * P)
  let R : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) -
      n * μ.real {ω' | U 0 ω' ∈ B n})
  have hsmall : Tendsto (fun n => μ.real {ω | U 0 ω ∈ B n}) atTop (𝓝 0) := by
    have h := shrinking_interval_probability μ (U 0) (hU 0).aemeasurable p y hy hcdf
    simpa [B, min_eq_right (hyp _), max_eq_left (hyp _)] using h
  have hr : TendstoInMeasure μ R atTop 0 :=
    shrinking_set_count_vanishes μ U B hU (fun _ => measurableSet_Ioc) hindep hident hsmall
  have hrm : ∀ n, AEMeasurable (R n) μ := by
    intro n
    have hi : ∀ i, Measurable (fun ω => (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) :=
      fun i => (measurable_const.indicator measurableSet_Ioc).comp (hU i)
    exact (((Finset.aemeasurable_fun_sum _ (fun i _ => (hi i).aemeasurable)).sub_const _).const_mul _)
  have hf0 := empirical_boundary_count_central_limit μ μ' U Y p hU hindep hident hY
  have hf : TendstoInDistribution X atTop Y (fun _ => μ) μ' := by
    apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) hf0
    intro n
    apply Filter.EventuallyEq.of_eq
    funext ω
    exact sqrt_mean_normalization n _ P
  have hrneg := const_mul_vanishes_in_probability μ R (-1) hr hrm
  have hs := hf.add_of_tendstoInMeasure_const (c := (0 : ℝ)) hrneg
    (fun n => (hrm n).const_mul (-1))
  have hs' : TendstoInDistribution (fun n ω => X n ω + -1 * R n ω) atTop Y (fun _ => μ) μ' := by
    simpa using hs
  convert hs' using 1
  funext n ω
  have heach (i : ℕ) :
      (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω) =
        thresholdIndicator U p i ω - (B n).indicator (fun _ => (1 : ℝ)) (U i ω) := by
    by_cases h1 : U i ω ≤ y n
    · have h2 : U i ω ≤ p := le_trans h1 (hyp n)
      simp [thresholdIndicator, B, h1, h2, not_lt_of_ge h1]
    · by_cases h2 : U i ω ≤ p
      · have h3 : y n < U i ω := lt_of_not_ge h1
        simp [thresholdIndicator, B, h1, h2, h3]
      · simp [thresholdIndicator, B, h1, h2]
  have hsum : (∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) =
      (∑ i ∈ Finset.range n, thresholdIndicator U p i ω) -
      (∑ i ∈ Finset.range n, (B n).indicator (fun _ => (1 : ℝ)) (U i ω)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => heach i)
  simp only [X, R, B, P]
  rw [hsum]
  ring

/-- The probability between two interior transformed-score boundaries is
    exactly their distance. -/
theorem transformed_interval_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map Z) x))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    μ.real {ω | ProbabilityTheory.cdf (μ.map Z) (Z ω) ∈ Set.Ioc a b} = b - a := by
  let U : Ω → ℝ := fun ω => ProbabilityTheory.cdf (μ.map Z) (Z ω)
  have hU : Measurable U := (ProbabilityTheory.monotone_cdf _).measurable.comp hZ
  let ν := μ.map U
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hU.aemeasurable
  have hca : ProbabilityTheory.cdf ν a = a :=
    score_cdf_transform_interior μ Z hZ hc a ha (lt_of_le_of_lt hab hb)
  have hcb : ProbabilityTheory.cdf ν b = b :=
    score_cdf_transform_interior μ Z hZ hc b (lt_of_lt_of_le ha hab) hb
  calc
    μ.real {ω | U ω ∈ Set.Ioc a b} = ν.real (Set.Ioc a b) := by
      unfold Measure.real
      rw [Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Ioc]
      rfl
    _ = ν.real (Set.Iic b) - ν.real (Set.Iic a) := by
      rw [← Set.Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic]
    _ = b - a := by rw [← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real, hca, hcb]

#print axioms transformed_interval_probability

/-- For CDF-transformed i.i.d. scores, a boundary moving down to an
    interior percentile has the usual centered binary-count limit. -/
theorem transformed_moving_boundary_count_above {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1) (hy : Tendsto y atTop (𝓝 p))
    (hpy : ∀ n, p ≤ y n)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * (p + μ.real {ω' | U 0 ω' ∈ Set.Ioc p (y n)})))
      atTop Y (fun _ => μ) μ' := by
  let F := ProbabilityTheory.cdf (μ.map (Z 0))
  let U : ℕ → Ω → ℝ := fun i ω => F (Z i ω)
  have hF : Measurable F := (ProbabilityTheory.monotone_cdf _).measurable
  have hU : ∀ i, Measurable (U i) := fun i => hF.comp (hZ i)
  haveI : IsProbabilityMeasure (μ.map (U 0)) := Measure.isProbabilityMeasure_map (hU 0).aemeasurable
  have hi := cdf_transform_iid μ Z hindep hident
  have hc' : ContinuousAt (fun x => ProbabilityTheory.cdf (μ.map (U 0)) x) p :=
    score_cdf_transform_continuousAt μ (Z 0) (hZ 0) hc p hp0 hp1
  have hP : μ.real {ω | U 0 ω ≤ p} = p := by
    have h := score_cdf_transform_interior μ (Z 0) (hZ 0) hc p hp0 hp1
    rw [ProbabilityTheory.cdf_eq_real] at h
    unfold Measure.real at h ⊢
    rw [Measure.map_apply_of_aemeasurable (hU 0).aemeasurable measurableSet_Iic] at h
    exact h
  have hY' : HasLaw Y (gaussianReal 0
      ((μ.real {ω | U 0 ω ≤ p}) * (1 - μ.real {ω | U 0 ω ≤ p})).toNNReal) μ' := by
    simpa [hP] using hY
  have h := moving_boundary_count_central_limit_above μ μ' U Y p y hU hi.1 hi.2 hy hpy hc' hY'
  simpa only [hP] using h

/-- For CDF-transformed i.i.d. scores, a boundary moving up to an
    interior percentile has the usual centered binary-count limit. -/
theorem transformed_moving_boundary_count_below {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1) (hy : Tendsto y atTop (𝓝 p))
    (hyp : ∀ n, y n ≤ p)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * (p - μ.real {ω' | U 0 ω' ∈ Set.Ioc (y n) p})))
      atTop Y (fun _ => μ) μ' := by
  let F := ProbabilityTheory.cdf (μ.map (Z 0))
  let U : ℕ → Ω → ℝ := fun i ω => F (Z i ω)
  have hF : Measurable F := (ProbabilityTheory.monotone_cdf _).measurable
  have hU : ∀ i, Measurable (U i) := fun i => hF.comp (hZ i)
  haveI : IsProbabilityMeasure (μ.map (U 0)) := Measure.isProbabilityMeasure_map (hU 0).aemeasurable
  have hi := cdf_transform_iid μ Z hindep hident
  have hc' : ContinuousAt (fun x => ProbabilityTheory.cdf (μ.map (U 0)) x) p :=
    score_cdf_transform_continuousAt μ (Z 0) (hZ 0) hc p hp0 hp1
  have hP : μ.real {ω | U 0 ω ≤ p} = p := by
    have h := score_cdf_transform_interior μ (Z 0) (hZ 0) hc p hp0 hp1
    rw [ProbabilityTheory.cdf_eq_real] at h
    unfold Measure.real at h ⊢
    rw [Measure.map_apply_of_aemeasurable (hU 0).aemeasurable measurableSet_Iic] at h
    exact h
  have hY' : HasLaw Y (gaussianReal 0
      ((μ.real {ω | U 0 ω ≤ p}) * (1 - μ.real {ω | U 0 ω ≤ p})).toNNReal) μ' := by
    simpa [hP] using hY
  have h := moving_boundary_count_central_limit_below μ μ' U Y p y hU hi.1 hi.2 hy hyp hc' hY'
  simpa only [hP] using h

#print axioms transformed_moving_boundary_count_below
#print axioms transformed_moving_boundary_count_above

/-- On an interior moving boundary above the target, the transformed count
    has the same limit when centered by the boundary itself. -/
theorem transformed_count_centered_at_boundary_above {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1) (hy : Tendsto y atTop (𝓝 p))
    (hpy : ∀ n, p ≤ y n) (hy1 : ∀ n, y n < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * y n)) atTop Y (fun _ => μ) μ' := by
  have h := transformed_moving_boundary_count_above μ μ' Z Y p y hZ hindep hident hc hp0 hp1 hy hpy hY
  apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) h
  intro n
  apply Filter.EventuallyEq.of_eq
  funext ω
  have hi := transformed_interval_probability μ (Z 0) (hZ 0) hc p (y n) hp0 (hpy n) (hy1 n)
  rw [hi]
  ring

/-- The matching centered count limit for an interior boundary below the target. -/
theorem transformed_count_centered_at_boundary_below {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ) (y : ℕ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1) (hy : Tendsto y atTop (𝓝 p))
    (hyp : ∀ n, y n ≤ p) (hy0 : ∀ n, 0 < y n)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * y n)) atTop Y (fun _ => μ) μ' := by
  have h := transformed_moving_boundary_count_below μ μ' Z Y p y hZ hindep hident hc hp0 hp1 hy hyp hY
  apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) h
  intro n
  apply Filter.EventuallyEq.of_eq
  funext ω
  have hi := transformed_interval_probability μ (Z 0) (hZ 0) hc (y n) p (hy0 n) (hyp n) hp1
  rw [hi]
  ring

#print axioms transformed_count_centered_at_boundary_above
#print axioms transformed_count_centered_at_boundary_below

/-- Distributional convergence implies convergence of boundary probabilities
    at points where the limit has no atom. -/
theorem cdf_event_limit_of_distribution_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (a : ℝ)
    (hlim : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hatom : (μ'.map Y) {a} = 0) :
    Tendsto (fun n => μ {ω | X n ω ≤ a}) atTop (𝓝 (μ' {ω | Y ω ≤ a})) := by
  have hf : (μ'.map Y) (frontier (Set.Iic a)) = 0 := by
    simpa only [frontier_Iic] using hatom
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim.tendsto hf
  convert h using 1
  · funext n
    change μ {ω | X n ω ≤ a} = (μ.map (X n)) (Set.Iic a)
    rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) measurableSet_Iic]
    rfl
  · congr 1
    change μ' {ω | Y ω ≤ a} = (μ'.map Y) (Set.Iic a)
    rw [Measure.map_apply_of_aemeasurable hlim.aemeasurable_limit measurableSet_Iic]
    rfl

/-- The same event-probability limit holds at boundaries converging to a
    continuity point of the limiting law. -/
theorem cdf_event_limit_at_moving_boundary {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (a : ℝ) (b : ℕ → ℝ)
    (hlim : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hb : Tendsto b atTop (𝓝 a)) (hatom : (μ'.map Y) {a} = 0) :
    Tendsto (fun n => μ {ω | X n ω ≤ b n}) atTop (𝓝 (μ' {ω | Y ω ≤ a})) := by
  let D : ℕ → Ω → ℝ := fun n _ => a - b n
  have hd : TendstoInMeasure μ D atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    apply ae_of_all
    intro ω
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hb
    simpa [D] using hh
  have hsum := hlim.add_of_tendstoInMeasure_const (c := (0 : ℝ)) hd
    (fun _ => aemeasurable_const)
  have hsum' : TendstoInDistribution (fun n ω => X n ω + D n ω) atTop Y (fun _ => μ) μ' := by
    simpa using hsum
  have hc := cdf_event_limit_of_distribution_limit μ μ' (fun n ω => X n ω + D n ω) Y a hsum' hatom
  convert hc using 1
  funext n
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, D]
  constructor <;> intro h <;> linarith

/-- Distributional convergence also controls strict upper-tail events at
    boundaries where the limiting distribution has no atom. -/
theorem upper_event_limit_of_distribution_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (a : ℝ)
    (hlim : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hatom : (μ'.map Y) {a} = 0) :
    Tendsto (fun n => μ {ω | a < X n ω}) atTop (𝓝 (μ' {ω | a < Y ω})) := by
  have hf : (μ'.map Y) (frontier (Set.Ioi a)) = 0 := by
    simpa only [frontier_Ioi] using hatom
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim.tendsto hf
  convert h using 1
  · funext n
    change μ {ω | a < X n ω} = (μ.map (X n)) (Set.Ioi a)
    rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) measurableSet_Ioi]
    rfl
  · congr 1
    change μ' {ω | a < Y ω} = (μ'.map Y) (Set.Ioi a)
    rw [Measure.map_apply_of_aemeasurable hlim.aemeasurable_limit measurableSet_Ioi]
    rfl

/-- Strict upper-tail probabilities also converge at a moving boundary. -/
theorem upper_event_limit_at_moving_boundary {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (a : ℝ) (b : ℕ → ℝ)
    (hlim : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hb : Tendsto b atTop (𝓝 a)) (hatom : (μ'.map Y) {a} = 0) :
    Tendsto (fun n => μ {ω | b n < X n ω}) atTop (𝓝 (μ' {ω | a < Y ω})) := by
  let D : ℕ → Ω → ℝ := fun n _ => a - b n
  have hd : TendstoInMeasure μ D atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    apply ae_of_all
    intro ω
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hb
    simpa [D] using hh
  have hsum := hlim.add_of_tendstoInMeasure_const (c := (0 : ℝ)) hd
    (fun _ => aemeasurable_const)
  have hsum' : TendstoInDistribution (fun n ω => X n ω + D n ω) atTop Y (fun _ => μ) μ' := by
    simpa using hsum
  have hc := upper_event_limit_of_distribution_limit μ μ' (fun n ω => X n ω + D n ω) Y a hsum' hatom
  convert hc using 1
  funext n
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, D]
  constructor <;> intro h <;> linarith

#print axioms upper_event_limit_of_distribution_limit
#print axioms upper_event_limit_at_moving_boundary

/-- Once the transformed order statistic's CLT is available, the paper's
    false-alarm CLT follows with the sign reversed.  The transformed
    order-statistic CLT itself is an explicit hypothesis here. -/
theorem quantile_false_alarm_limit_of_order_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (hZ : AEMeasurable (Z 0) μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n)
    (α : ℝ) (Y : Ω' → ℝ)
    (hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n + 2 : ℕ) *
        (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
          (Finset.range (n + 2)) (k n) (by simpa using hk n) - (1 - α)))
      atTop Y (fun _ => μ) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n + 2 : ℕ) *
        (μ.real {ω' | empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω < Z 0 ω'} - α))
      atTop (fun ω => -Y ω) (fun _ => μ) μ' := by
  have hn := hlimit.continuous_comp (g := fun x : ℝ => -x) (by fun_prop)
  convert hn using 1
  funext n ω
  rw [empirical_order_quantile_false_alarm μ Z hZ (n + 2) (k n) (hk n) (hkp n) ω]
  simp only [Function.comp_apply]
  ring

/-- The rank conditions in the interpolation bridge are jointly
    satisfiable, including at the first index. -/
theorem interpolation_rank_conditions_consistent :
    ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ (∀ n, k n + 1 ≤ n + 2) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro n
    simp
  · intro n
    simp

#print axioms interpolation_rank_conditions_consistent

/-- Both ranks used by linear percentile interpolation differ from
    the ideal real-valued rank by at most two. -/
theorem interpolation_rank_error_bounded (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j ≤ 2) :
    |((⌊(n : ℝ) * p⌋₊ + j : ℕ) : ℝ) - (n + 1 : ℕ) * p| ≤ 2 := by
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)
  have hf' := Nat.lt_floor_add_one ((n : ℝ) * p)
  have hj0' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ 2 := by exact_mod_cast hj1
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

/-- Consequently, the rank rounding error is negligible at root-n scale,
    for either adjacent rank used in interpolation. -/
theorem interpolation_rank_error_root_n_vanishes (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j ≤ 2) :
    Tendsto (fun n : ℕ => (((⌊(n : ℝ) * p⌋₊ + j : ℕ) : ℝ) -
      (n + 1 : ℕ) * p) / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnat)
  have hb : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n + 1 : ℕ))⁻¹) atTop (𝓝 0) := by
    simpa using hi.const_mul 2
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [] with n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (interpolation_rank_error_bounded p hp0 hp1 n j hj0 hj1)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- For an interior percentile, both interpolating ranks eventually lie
    inside the sample. -/
theorem interpolation_ranks_eventually_valid (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) * p⌋₊ + 2 ≤ n + 1 := by
  have hdiv : Tendsto (fun n : ℕ => (1 - p) * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hp1) tendsto_natCast_atTop_atTop
  filter_upwards [hdiv.eventually_ge_atTop 1] with n hn
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)
  have : ((⌊(n : ℝ) * p⌋₊ + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

#print axioms interpolation_ranks_eventually_valid
#print axioms interpolation_rank_error_bounded
#print axioms interpolation_rank_error_root_n_vanishes

/-- The moving count boundary consists of the normalized rank error,
    a one-rank correction, and minus the desired order-statistic boundary. -/
theorem centered_rank_boundary_identity (N : ℕ) (hN : 0 < N) (k : ℕ) (p x : ℝ) :
    (Real.sqrt N)⁻¹ * ((k : ℝ) - 1 - N * (p + x / Real.sqrt N)) =
      ((k : ℝ) - N * p) / Real.sqrt N - (Real.sqrt N)⁻¹ - x := by
  have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hsq := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
  field_simp
  nlinarith [congrArg (fun r : ℝ => r * x) hsq]

/-- If rank rounding is negligible, the centered count boundary tends
    to minus the requested order-statistic boundary. -/
theorem centered_rank_boundary_tends (k : ℕ → ℕ) (p x : ℝ)
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Real.sqrt (n + 2 : ℕ))⁻¹ *
      ((k n : ℝ) - 1 - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ))))
      atTop (𝓝 (-x)) := by
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n + 2 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnat)
  have h := (hround.sub hi).sub_const x
  have heq : (fun n : ℕ => (Real.sqrt (n + 2 : ℕ))⁻¹ *
      ((k n : ℝ) - 1 - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ)))) =
      (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) / Real.sqrt (n + 2 : ℕ) -
        (Real.sqrt (n + 2 : ℕ))⁻¹ - x) := by
    funext n
    exact centered_rank_boundary_identity (n + 2) (by omega) (k n) p x
  rw [heq]
  simpa using h

/-- Keep early moving boundaries inside (0,1); after finitely many terms
    this equals the desired p + x / sqrt(n). -/
noncomputable def safeMovingBoundary (p x : ℝ) (n : ℕ) : ℝ :=
  if 0 < p + x / Real.sqrt n ∧ p + x / Real.sqrt n < 1 then
    p + x / Real.sqrt n else p

theorem safe_moving_boundary_properties (p x : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (safeMovingBoundary p x) atTop (𝓝 p) ∧
    (∀ n, 0 < safeMovingBoundary p x n ∧ safeMovingBoundary p x n < 1) ∧
    (∀ᶠ n in atTop, safeMovingBoundary p x n = p + x / Real.sqrt n) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => p + x / Real.sqrt n) atTop (𝓝 p) := by
    have h := (hi.const_mul x).const_add p
    simpa [div_eq_mul_inv] using h
  have he : ∀ᶠ n : ℕ in atTop, 0 < p + x / Real.sqrt n ∧ p + x / Real.sqrt n < 1 :=
    hr.eventually (Ioo_mem_nhds hp0 hp1)
  have heq : ∀ᶠ n in atTop, safeMovingBoundary p x n = p + x / Real.sqrt n := by
    filter_upwards [he] with n hn
    simp [safeMovingBoundary, hn]
  refine ⟨?_, ?_, heq⟩
  · exact hr.congr' (heq.mono fun _ h => h.symm)
  · intro n
    simp only [safeMovingBoundary]
    split_ifs with h
    · exact h
    · exact ⟨hp0, hp1⟩

theorem safe_moving_boundary_side (p x : ℝ) (n : ℕ) :
    (0 ≤ x → p ≤ safeMovingBoundary p x n) ∧
    (x ≤ 0 → safeMovingBoundary p x n ≤ p) := by
  simp only [safeMovingBoundary]
  split_ifs with h
  · constructor <;> intro hx
    · have hdiv : 0 ≤ x / Real.sqrt n := div_nonneg hx (Real.sqrt_nonneg _)
      linarith
    · have hdiv : x / Real.sqrt n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg _)
      linarith
  · simp

#print axioms safe_moving_boundary_properties
#print axioms safe_moving_boundary_side

/-- Reindexing a distributional limit by a sequence tending to infinity
    preserves the limit. -/
theorem distribution_limit_reindex {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop)
    (h : TendstoInDistribution X atTop Y (fun _ => μ) μ') :
    TendstoInDistribution (fun n => X (r n)) atTop Y (fun _ => μ) μ' where
  forall_aemeasurable n := h.forall_aemeasurable (r n)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hr

/-- Changing finitely many members of a measurable random-variable sequence
    does not change its distributional limit. -/
theorem distribution_limit_eventually_equal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X X' : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (h : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hm : ∀ n, AEMeasurable (X' n) μ) (heq : ∀ᶠ n in atTop, X n = X' n) :
    TendstoInDistribution X' atTop Y (fun _ => μ) μ' where
  forall_aemeasurable := hm
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    apply h.tendsto.congr'
    filter_upwards [heq] with n hn
    apply Subtype.ext
    exact congrArg (fun f => μ.map f) hn

#print axioms distribution_limit_reindex
#print axioms distribution_limit_eventually_equal

/-- The transformed count at p + x / sqrt(n+2) has the normal limit. -/
theorem transformed_count_at_root_n_boundary {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p x : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun n ω => (Real.sqrt (n + 2 : ℕ))⁻¹ *
        ((∑ i ∈ Finset.range (n + 2), (Set.Iic (p + x / Real.sqrt (n + 2 : ℕ))).indicator
          (fun _ => (1 : ℝ)) (U i ω)) - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ))))
      atTop Y (fun _ => μ) μ' := by
  let U : ℕ → Ω → ℝ := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
  let y := safeMovingBoundary p x
  have hy := safe_moving_boundary_properties p x hp0 hp1
  have hcut : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((∑ i ∈ Finset.range n, (Set.Iic (y n)).indicator (fun _ => (1 : ℝ)) (U i ω)) -
          n * y n)) atTop Y (fun _ => μ) μ' := by
    rcases le_total 0 x with hx | hx
    · exact transformed_count_centered_at_boundary_above μ μ' Z Y p y hZ hindep hident hc hp0 hp1
        hy.1 (fun n => (safe_moving_boundary_side p x n).1 hx) (fun n => (hy.2.1 n).2) hY
    · exact transformed_count_centered_at_boundary_below μ μ' Z Y p y hZ hindep hident hc hp0 hp1
        hy.1 (fun n => (safe_moving_boundary_side p x n).2 hx) (fun n => (hy.2.1 n).1) hY
  have hshift := distribution_limit_reindex μ μ' _ Y (fun n => n + 2) (tendsto_add_atTop_nat 2) hcut
  apply distribution_limit_eventually_equal μ μ' _ _ Y hshift
  · intro n
    have hF : Measurable (ProbabilityTheory.cdf (μ.map (Z 0))) := (ProbabilityTheory.monotone_cdf _).measurable
    have hU : ∀ i, Measurable (U i) := fun i => hF.comp (hZ i)
    have hi : ∀ i, Measurable (fun ω => (Set.Iic (p + x / Real.sqrt (n + 2 : ℕ))).indicator
        (fun _ => (1 : ℝ)) (U i ω)) := fun i =>
      (measurable_const.indicator measurableSet_Iic).comp (hU i)
    exact (((Finset.aemeasurable_fun_sum _ (fun i _ => (hi i).aemeasurable)).sub_const _).const_mul _)
  · have he := (tendsto_add_atTop_nat 2).eventually hy.2.2
    filter_upwards [he] with n hn
    change y (n + 2) = p + x / Real.sqrt (n + 2 : ℕ) at hn
    rw [hn]

#print axioms transformed_count_at_root_n_boundary

/-- The centered-count limit and negligible rank rounding imply convergence
    of each order-statistic boundary probability. -/
theorem order_boundary_probability_of_count_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n) (p x : ℝ)
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0))
    (hcount : TendstoInDistribution
      (fun n ω => (Real.sqrt (n + 2 : ℕ))⁻¹ *
        ((∑ i ∈ Finset.range (n + 2), (Set.Iic (p + x / Real.sqrt (n + 2 : ℕ))).indicator
          (fun _ => (1 : ℝ)) (U i ω)) - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ))))
      atTop Y (fun _ => μ) μ')
    (hatom : (μ'.map Y) {-x} = 0) :
    Tendsto (fun n => μ {ω | Real.sqrt (n + 2 : ℕ) *
      (kthValue (fun i => U i ω) (Finset.range (n + 2)) (k n) (by simpa using hk n) - p) ≤ x})
      atTop (𝓝 (μ' {ω | -x < Y ω})) := by
  let X : ℕ → Ω → ℝ := fun n ω => (Real.sqrt (n + 2 : ℕ))⁻¹ *
    ((∑ i ∈ Finset.range (n + 2), (Set.Iic (p + x / Real.sqrt (n + 2 : ℕ))).indicator
      (fun _ => (1 : ℝ)) (U i ω)) - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ)))
  let b : ℕ → ℝ := fun n => (Real.sqrt (n + 2 : ℕ))⁻¹ *
    ((k n : ℝ) - 1 - (n + 2 : ℕ) * (p + x / Real.sqrt (n + 2 : ℕ)))
  have hb : Tendsto b atTop (𝓝 (-x)) := centered_rank_boundary_tends k p x hround
  have ht := upper_event_limit_at_moving_boundary μ μ' X Y (-x) b hcount hb hatom
  convert ht using 1
  funext n
  congr 1
  ext ω
  have hp : 0 < Real.sqrt (n + 2 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have he := scaled_order_event_iff_centered_count (fun i => U i ω) (Finset.range (n + 2))
    (k n) (by simpa using hk n) (hkp n) p x _ hp
  simp only [Finset.card_range] at he
  simp only [Set.mem_setOf_eq, X, b]
  rw [boundary_indicator_sum_eq_count]
  exact he

/-- The transformed order statistic has the correct limiting probability
    at every boundary where the Gaussian count limit has no atom. -/
theorem transformed_order_boundary_probability {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n) (p x : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ')
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0))
    (hatom : (μ'.map Y) {-x} = 0) :
    Tendsto (fun n => μ {ω | Real.sqrt (n + 2 : ℕ) *
      (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
        (Finset.range (n + 2)) (k n) (by simpa using hk n) - p) ≤ x})
      atTop (𝓝 (μ' {ω | -x < Y ω})) := by
  exact order_boundary_probability_of_count_limit μ μ'
    (fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)) Y k hk hkp p x hround
    (transformed_count_at_root_n_boundary μ μ' Z Y p x hZ hindep hident hc hp0 hp1 hY) hatom

/-- The nondegenerate centered Gaussian is atomless and symmetric. -/
theorem centered_gaussian_atomless_and_mirror {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (v : NNReal)
    (hv : v ≠ 0) (hY : HasLaw Y (gaussianReal 0 v) μ) (x : ℝ) :
    (μ.map Y) {-x} = 0 ∧ μ {ω | -x < Y ω} = μ {ω | Y ω ≤ x} := by
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have hatom : (μ.map Y) {-x} = 0 := by rw [hY.map_eq]; exact measure_singleton _
  have hneg : HasLaw (-Y) (gaussianReal 0 v) μ := by
    simpa using gaussianReal_neg hY
  have hsets : {ω | -x < Y ω} = (-Y) ⁻¹' Set.Iio x := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  have hsets' : {ω | Y ω ≤ x} = Y ⁻¹' Set.Iic x := rfl
  refine ⟨hatom, ?_⟩
  rw [hsets, hsets', ← Measure.map_apply_of_aemeasurable hneg.aemeasurable measurableSet_Iio,
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iic,
    hneg.map_eq, hY.map_eq]
  exact measure_congr Iio_ae_eq_Iic

/-- Pointwise convergence on real half-lines implies weak convergence of
    probability measures. -/
theorem cdf_pointwise_implies_weak (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ)
    (h : ∀ x : ℝ, Tendsto (fun n => (νs n : Measure ℝ) (Set.Iic x)) atTop
      (𝓝 ((ν : Measure ℝ) (Set.Iic x)))) :
    Tendsto νs atTop (𝓝 ν) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ Set.Ioc a b = s}
  have hpi : IsPiSystem S := isPiSystem_Ioc (fun x : ℝ => x) (fun x : ℝ => x)
  apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · intro s hs
    obtain ⟨a, b, _, rfl⟩ := hs
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    let c := (x + b) / 2
    have hxc : x < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    refine ⟨Set.Ioc a c, ⟨a, c, lt_trans hax hxc, rfl⟩, Ioc_mem_nhds hax hxc, ?_⟩
    intro z hz
    apply hsub
    exact ⟨hz.1, lt_of_le_of_lt hz.2 hcb⟩
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := hs
    have ha : Tendsto (fun n => (νs n : Measure ℝ).real (Set.Iic a)) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Iic a))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h a)
    have hb : Tendsto (fun n => (νs n : Measure ℝ).real (Set.Iic b)) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Iic b))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h b)
    have hd := hb.sub ha
    have hi (m : Measure ℝ) [IsProbabilityMeasure m] :
        m.real (Set.Ioc a b) = m.real (Set.Iic b) - m.real (Set.Iic a) := by
      rw [← Set.Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    have ht : Tendsto (fun n => (νs n : Measure ℝ).real (Set.Ioc a b)) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Ioc a b))) := by
      simpa only [hi] using hd
    apply (ENNReal.tendsto_toNNReal_iff (measure_ne_top _ _) (fun n => measure_ne_top _ _)).2
    apply (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)).1
    exact ht

#print axioms cdf_pointwise_implies_weak

/-- Pointwise convergence of the transformed order-statistic CDF to the
    centered Gaussian CDF, without assuming the count or order CLT. -/
theorem transformed_order_gaussian_cdf_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n) (p x : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ')
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun n => μ {ω | Real.sqrt (n + 2 : ℕ) *
      (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
        (Finset.range (n + 2)) (k n) (by simpa using hk n) - p) ≤ x})
      atTop (𝓝 (μ' {ω | Y ω ≤ x})) := by
  have hv : (p * (1 - p)).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1)))
  have hm := centered_gaussian_atomless_and_mirror μ' Y _ hv hY x
  have h := transformed_order_boundary_probability μ μ' Z Y k hk hkp p x hZ hindep hident hc
    hp0 hp1 hY hround hm.1
  simpa only [hm.2] using h

/-- The full distributional limit for the transformed order statistic. -/
theorem transformed_order_gaussian_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n) (p : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ')
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
          (Finset.range (n + 2)) (k n) (by simpa using hk n) - p))
      atTop Y (fun _ => μ) μ' := by
  let X : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n + 2 : ℕ) *
    (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
      (Finset.range (n + 2)) (k n) (by simpa using hk n) - p)
  have hF : Measurable (ProbabilityTheory.cdf (μ.map (Z 0))) :=
    (ProbabilityTheory.monotone_cdf _).measurable
  have hXm : ∀ n, AEMeasurable (X n) μ := by
    intro n
    have hv : AEMeasurable (fun ω i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)) μ :=
      aemeasurable_pi_lambda _ (fun i => (hF.comp (hZ i)).aemeasurable)
    have ho := (measurable_kthValue (Finset.range (n + 2)) (k n) (by simpa using hk n)).comp_aemeasurable hv
    exact (ho.sub_const p).const_mul _
  let νs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hXm n)⟩
  let ν : ProbabilityMeasure ℝ := ⟨μ'.map Y, Measure.isProbabilityMeasure_map hY.aemeasurable⟩
  have hcdf : ∀ x : ℝ, Tendsto (fun n => (νs n : Measure ℝ) (Set.Iic x)) atTop
      (𝓝 ((ν : Measure ℝ) (Set.Iic x))) := by
    intro x
    have h := transformed_order_gaussian_cdf_limit μ μ' Z Y k hk hkp p x hZ hindep hident hc
      hp0 hp1 hY hround
    change Tendsto (fun n => (μ.map (X n)) (Set.Iic x)) atTop
      (𝓝 ((μ'.map Y) (Set.Iic x)))
    simp only [Measure.map_apply_of_aemeasurable (hXm _) measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iic]
    exact h
  exact ⟨hXm, hY.aemeasurable, cdf_pointwise_implies_weak νs ν hcdf⟩

/-- The complete percentile false-alarm CLT for an empirical order quantile.
    The limiting variable -Y has the same centered Gaussian law as Y. -/
theorem empirical_order_false_alarm_gaussian_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hkp : ∀ n, 0 < k n) (α : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hY : HasLaw Y (gaussianReal 0 ((1 - α) * α).toNNReal) μ')
    (hround : Tendsto (fun n : ℕ => ((k n : ℝ) - (n + 2 : ℕ) * (1 - α)) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (μ.real {ω' | empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω < Z 0 ω'} - α))
      atTop (fun ω => -Y ω) (fun _ => μ) μ' ∧
    HasLaw (fun ω => -Y ω) (gaussianReal 0 (α * (1 - α)).toNNReal) μ' := by
  have hp0 : 0 < 1 - α := sub_pos.mpr hα1
  have hp1 : 1 - α < 1 := by linarith
  have hY' : HasLaw Y (gaussianReal 0 ((1 - α) * (1 - (1 - α))).toNNReal) μ' := by
    simpa using hY
  have hlim := transformed_order_gaussian_limit μ μ' Z Y k hk hkp (1 - α) hZ hindep hident hc
    hp0 hp1 hY' hround
  refine ⟨quantile_false_alarm_limit_of_order_limit μ μ' Z (hZ 0).aemeasurable k hk hkp α Y hlim, ?_⟩
  have hn := gaussianReal_neg hY
  simpa [Pi.neg_def, mul_comm] using hn

#print axioms empirical_order_false_alarm_gaussian_limit

#print axioms transformed_order_gaussian_limit

#print axioms transformed_order_gaussian_cdf_limit

#print axioms centered_gaussian_atomless_and_mirror

#print axioms transformed_order_boundary_probability

#print axioms order_boundary_probability_of_count_limit

#print axioms centered_rank_boundary_identity
#print axioms centered_rank_boundary_tends

/-- Lower rank of linear percentile interpolation for a sample of n+2.
    The minimum only handles initial cases where the upper rank is unavailable;
    it is eventually the usual floor-based interpolation rank. -/
noncomputable def interpolationLowerRank (p : ℝ) (n : ℕ) : ℕ :=
  min (⌊((n + 1 : ℕ) : ℝ) * p⌋₊ + 1) (n + 1)

theorem interpolation_lower_rank_valid (p : ℝ) (n : ℕ) :
    0 < interpolationLowerRank p n ∧ interpolationLowerRank p n + 1 ≤ n + 2 := by
  unfold interpolationLowerRank
  constructor
  · exact lt_min (by omega) (by omega)
  · have h := min_le_right (⌊((n + 1 : ℕ) : ℝ) * p⌋₊ + 1) (n + 1)
    omega

theorem interpolation_lower_rank_eventually_formula (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, interpolationLowerRank p n = ⌊((n + 1 : ℕ) : ℝ) * p⌋₊ + 1 := by
  have h := (tendsto_add_atTop_nat 1).eventually (interpolation_ranks_eventually_valid p hp0 hp1)
  filter_upwards [h] with n hn
  unfold interpolationLowerRank
  apply min_eq_left
  omega

theorem interpolation_lower_rank_rounding_vanishes (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => ((interpolationLowerRank p n : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0) := by
  have hraw := interpolation_rank_error_root_n_vanishes p hp0 (le_of_lt hp1) 1 (by omega) (by omega)
  have hshift := hraw.comp (tendsto_add_atTop_nat 1)
  apply hshift.congr'
  filter_upwards [interpolation_lower_rank_eventually_formula p hp0 hp1] with n hn
  simp only [Function.comp_apply] at *
  rw [hn]

/-- The neighboring upper interpolation rank has the same asymptotic
    position as the lower rank. -/
theorem interpolation_upper_rank_rounding_vanishes (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => (((interpolationLowerRank p n + 1 : ℕ) : ℝ) - (n + 2 : ℕ) * p) /
      Real.sqrt (n + 2 : ℕ)) atTop (𝓝 0) := by
  have hbase := interpolation_lower_rank_rounding_vanishes p hp0 hp1
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n + 2 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnat)
  have h := hbase.add hi
  convert h using 1
  · funext n
    push_cast
    rw [div_eq_mul_inv]
    ring
  · simp

/-- Both ranks surrounding the interpolated percentile have the same
    Gaussian limit after applying the score CDF. -/
theorem interpolation_neighboring_orders_gaussian_limits {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let kl := interpolationLowerRank p
    let ku := fun n => kl n + 1
    let U := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (kthValue (fun i => U i ω) (Finset.range (n + 2)) (kl n)
          (by simp only [Finset.card_range]; dsimp [kl]; have h := (interpolation_lower_rank_valid p n).2; omega) - p))
      atTop Y (fun _ => μ) μ' ∧
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (kthValue (fun i => U i ω) (Finset.range (n + 2)) (ku n)
          (by simp only [Finset.card_range]; dsimp [ku, kl]; exact (interpolation_lower_rank_valid p n).2) - p))
      atTop Y (fun _ => μ) μ' := by
  let kl := interpolationLowerRank p
  let ku := fun n => kl n + 1
  have hkl : ∀ n, kl n ≤ n + 2 := fun n => by
    change interpolationLowerRank p n ≤ n + 2
    have h := (interpolation_lower_rank_valid p n).2
    omega
  have hkp : ∀ n, 0 < kl n := fun n => (interpolation_lower_rank_valid p n).1
  have hku : ∀ n, ku n ≤ n + 2 := fun n => (interpolation_lower_rank_valid p n).2
  have hkup : ∀ n, 0 < ku n := fun n => by dsimp [ku]; omega
  exact ⟨transformed_order_gaussian_limit μ μ' Z Y kl hkl hkp p hZ hindep hident hc hp0 hp1 hY
      (interpolation_lower_rank_rounding_vanishes p hp0.le hp1),
    transformed_order_gaussian_limit μ μ' Z Y ku hku hkup p hZ hindep hident hc hp0 hp1 hY
      (interpolation_upper_rank_rounding_vanishes p hp0.le hp1)⟩

#print axioms interpolation_neighboring_orders_gaussian_limits

#print axioms interpolation_upper_rank_rounding_vanishes

#print axioms interpolation_lower_rank_valid
#print axioms interpolation_lower_rank_eventually_formula
#print axioms interpolation_lower_rank_rounding_vanishes

/-- Ordered random variables with a common weak limit become close after any
    bounded continuous monotone transformation. -/
theorem ordered_transformed_gap_vanishes {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X W : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (f : BoundedContinuousFunction ℝ ℝ)
    (hf : Monotone f) (hle : ∀ n ω, X n ω ≤ W n ω)
    (hX : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hW : TendstoInDistribution W atTop Y (fun _ => μ) μ') :
    TendstoInMeasure μ (fun n ω => f (W n ω) - f (X n ω)) atTop 0 := by
  let D : ℕ → Ω → ℝ := fun n ω => f (W n ω) - f (X n ω)
  have hiX : ∀ n, Integrable (fun ω => f (X n ω)) μ := by
    intro n
    exact (f.integrable (μ.map (X n))).comp_aemeasurable (hX.forall_aemeasurable n)
  have hiW : ∀ n, Integrable (fun ω => f (W n ω)) μ := by
    intro n
    exact (f.integrable (μ.map (W n))).comp_aemeasurable (hW.forall_aemeasurable n)
  have hiD : ∀ n, Integrable (D n) μ := fun n => (hiW n).sub (hiX n)
  have hex := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hX.tendsto) f
  have hew := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW.tendsto) f
  change Tendsto (fun n => ∫ x, f x ∂(μ.map (X n))) atTop
    (𝓝 (∫ x, f x ∂(μ'.map Y))) at hex
  change Tendsto (fun n => ∫ x, f x ∂(μ.map (W n))) atTop
    (𝓝 (∫ x, f x ∂(μ'.map Y))) at hew
  have hmean : Tendsto (fun n => ∫ ω, D n ω ∂μ) atTop (𝓝 0) := by
    have hh := hew.sub hex
    have heqX (n : ℕ) : (∫ x, f x ∂(μ.map (X n))) = ∫ ω, f (X n ω) ∂μ :=
      integral_map (hX.forall_aemeasurable n) f.continuous.stronglyMeasurable.aestronglyMeasurable
    have heqW (n : ℕ) : (∫ x, f x ∂(μ.map (W n))) = ∫ ω, f (W n ω) ∂μ :=
      integral_map (hW.forall_aemeasurable n) f.continuous.stronglyMeasurable.aestronglyMeasurable
    simp only [heqX, heqW, sub_self] at hh
    simpa only [D, integral_sub (hiW _) (hiX _)] using hh
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb : Tendsto (fun n => ENNReal.ofReal ((∫ ω, D n ω ∂μ) / ε)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hmean.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb ?_ ?_
  · intro n
    exact zero_le _
  · intro n
    have hint := (hiD n).div_const ε
    have hn : 0 ≤ᵐ[μ] (fun ω => D n ω / ε) := by
      apply ae_of_all
      intro ω
      exact div_nonneg (sub_nonneg.mpr (hf (hle n ω))) hε.le
    have hmark := hint.measure_le_integral hn (s := {ω | ε ≤ ‖D n ω‖}) (by
      intro ω hω
      have hdn : 0 ≤ D n ω := sub_nonneg.mpr (hf (hle n ω))
      have hω' : ε ≤ D n ω := by simpa [Real.norm_eq_abs, abs_of_nonneg hdn] using hω
      exact (le_div_iff₀ hε).2 (by simpa using hω'))
    simpa only [Pi.zero_apply, sub_zero, integral_div] using hmark

#print axioms ordered_transformed_gap_vanishes

/-- A bounded, strictly increasing continuous transform of real numbers. -/
noncomputable def boundedArctan : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.arctan, Real.continuous_arctan⟩ Real.pi (by
    intro x y
    change dist (Real.arctan x) (Real.arctan y) ≤ Real.pi
    rw [Real.dist_eq, abs_le]
    have hx := Real.arctan_mem_Ioo x
    have hy := Real.arctan_mem_Ioo y
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

theorem bounded_arctan_strictMono : StrictMono boundedArctan := Real.arctan_strictMono

/-- Ordered sequences with a common limit have a vanishing arctangent gap. -/
theorem ordered_arctan_gap_vanishes {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X W : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hle : ∀ n ω, X n ω ≤ W n ω)
    (hX : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hW : TendstoInDistribution W atTop Y (fun _ => μ) μ') :
    TendstoInMeasure μ (fun n ω => Real.arctan (W n ω) - Real.arctan (X n ω)) atTop 0 :=
  ordered_transformed_gap_vanishes μ μ' X W Y boundedArctan bounded_arctan_strictMono.monotone hle hX hW

#print axioms bounded_arctan_strictMono
#print axioms ordered_arctan_gap_vanishes

/-- On a bounded range, a fixed positive score gap forces a uniformly
    positive arctangent gap. Only the lower score needs to be bounded. -/
theorem arctan_gap_bounded_below (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, |a| ≤ M → ε ≤ b - a →
      δ ≤ Real.arctan b - Real.arctan a := by
  let g : ℝ → ℝ := fun x => Real.arctan (x + ε) - Real.arctan x
  have hg : Continuous g := (Real.continuous_arctan.comp (continuous_id.add continuous_const)).sub Real.continuous_arctan
  have hne : (Set.Icc (-M) M).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  have hzpos : 0 < g z := by
    dsimp [g]
    have h := Real.arctan_strictMono (show z < z + ε by linarith)
    linarith
  refine ⟨g z, hzpos, ?_⟩
  intro a b ha hab
  have ha' : a ∈ Set.Icc (-M) M := abs_le.mp ha
  have hmin' : g z ≤ g a := hmin ha'
  have hmono : Real.arctan (a + ε) ≤ Real.arctan b :=
    Real.arctan_mono (by linarith)
  dsimp [g] at hmin'
  linarith

/-- A large ordered gap is contained in the union of a lower-score tail
    event and a large arctangent-gap event. -/
theorem ordered_gap_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X W : Ω → ℝ) (hle : ∀ ω, X ω ≤ W ω)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, μ {ω | ε ≤ |W ω - X ω|} ≤
      μ {ω | M < |X ω|} + μ {ω | δ ≤ |Real.arctan (W ω) - Real.arctan (X ω)|} := by
  obtain ⟨δ, hδ, hbound⟩ := arctan_gap_bounded_below M ε hM hε
  refine ⟨δ, hδ, ?_⟩
  calc
    μ {ω | ε ≤ |W ω - X ω|} ≤
        μ ({ω | M < |X ω|} ∪ {ω | δ ≤ |Real.arctan (W ω) - Real.arctan (X ω)|}) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
      by_cases ht : M < |X ω|
      · exact Or.inl ht
      · right
        have ha : |X ω| ≤ M := le_of_not_gt ht
        have hdiff : 0 ≤ W ω - X ω := sub_nonneg.mpr (hle ω)
        rw [abs_of_nonneg hdiff] at hω
        have ha' := hbound (X ω) (W ω) ha hω
        have hg : 0 ≤ Real.arctan (W ω) - Real.arctan (X ω) :=
          sub_nonneg.mpr (Real.arctan_mono (hle ω))
        simpa [abs_of_nonneg hg] using ha'
    _ ≤ μ {ω | M < |X ω|} + μ {ω | δ ≤ |Real.arctan (W ω) - Real.arctan (X ω)|} :=
      measure_union_le _ _

/-- If the lower variable has asymptotically tight tails, a vanishing
    arctangent gap implies that the original ordered gap vanishes. -/
theorem ordered_gap_vanishes_of_tight_and_arctan {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X W : ℕ → Ω → ℝ) (hle : ∀ n ω, X n ω ≤ W n ω)
    (htight : ∀ η : ENNReal, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in atTop, μ {ω | M < |X n ω|} ≤ η)
    (harctan : TendstoInMeasure μ (fun n ω => Real.arctan (W n ω) - Real.arctan (X n ω)) atTop 0) :
    TendstoInMeasure μ (fun n ω => W n ω - X n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at harctan ⊢
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  have hhalf : 0 < η / 2 := ENNReal.half_pos (ne_of_gt hη)
  obtain ⟨M, hM, htail⟩ := htight (η / 2) hhalf
  obtain ⟨δ, hδ, hbound⟩ := ordered_gap_probability_bound μ (X 0) (W 0) (hle 0) M ε hM hε
  -- The modulus depends only on M and ε, so use it uniformly for every n.
  obtain ⟨d, hd, hmod⟩ := arctan_gap_bounded_below M ε hM hε
  have hsmall := ENNReal.tendsto_nhds_zero.mp (harctan d hd) (η / 2) hhalf
  filter_upwards [htail, hsmall] with n hn hn'
  have hs : {ω | ε ≤ ‖(W n ω - X n ω) - 0‖} ⊆
      {ω | M < |X n ω|} ∪ {ω | d ≤ ‖(Real.arctan (W n ω) - Real.arctan (X n ω)) - 0‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_cases ht : M < |X n ω|
    · exact Or.inl ht
    · right
      have hdiff : 0 ≤ W n ω - X n ω := sub_nonneg.mpr (hle n ω)
      rw [abs_of_nonneg hdiff] at hω
      have ha := hmod (X n ω) (W n ω) (le_of_not_gt ht) hω
      have hg : 0 ≤ Real.arctan (W n ω) - Real.arctan (X n ω) :=
        sub_nonneg.mpr (Real.arctan_mono (hle n ω))
      simpa [abs_of_nonneg hg] using ha
  calc
    μ {ω | ε ≤ ‖(W n ω - X n ω) - 0‖} ≤
        μ ({ω | M < |X n ω|} ∪ {ω | d ≤ ‖(Real.arctan (W n ω) - Real.arctan (X n ω)) - 0‖}) := measure_mono hs
    _ ≤ μ {ω | M < |X n ω|} + μ {ω | d ≤ ‖(Real.arctan (W n ω) - Real.arctan (X n ω)) - 0‖} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn hn'
    _ = η := ENNReal.add_halves η

#print axioms ordered_gap_vanishes_of_tight_and_arctan
#print axioms ordered_gap_probability_bound
/-- Every weakly convergent sequence of real-valued random variables has
    asymptotically tight tails. -/
theorem distribution_limit_tails_tight {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hX : TendstoInDistribution X atTop Y (fun _ => μ) μ') :
    ∀ η : ENNReal, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n in atTop, μ {ω | M < |X n ω|} ≤ η := by
  intro η hη
  let ν := μ'.map Y
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable_limit
  let F : ℕ → Set ℝ := fun m => {x | (m : ℝ) ≤ |x|}
  have hclosed (m : ℕ) : IsClosed (F m) := isClosed_le continuous_const continuous_abs
  have hanti : Antitone F := by
    intro a b hab x hx
    change (a : ℝ) ≤ |x|
    change (b : ℝ) ≤ |x| at hx
    exact (Nat.cast_le.mpr hab).trans hx
  have hempty : (⋂ m, F m) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.notMem_empty, iff_false]
    intro hx
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    have hx' : x ∈ F m := hx m
    change (m : ℝ) ≤ |x| at hx'
    linarith
  have ht : Tendsto (fun m => ν (F m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := F) (fun m => (hclosed m).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ν (F 0)⟩
    simpa only [Function.comp_apply, hempty, measure_empty] using h
  have hex : ∃ m : ℕ, ν (F m) < η := (ht.eventually (eventually_lt_nhds hη)).exists
  obtain ⟨m, hm⟩ := hex
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hclosed m)
  have hevent : ∀ᶠ n in atTop, (μ.map (X n)) (F m) < η := by
    apply ((Filter.limsup_le_iff).mp hlim) η
    exact hm
  refine ⟨m, Nat.cast_nonneg _, ?_⟩
  filter_upwards [hevent] with n hn
  have hsub : {ω | (m : ℝ) < |X n ω|} ⊆ (X n) ⁻¹' F m := by
    intro ω hω
    change (m : ℝ) < |X n ω| at hω
    change (m : ℝ) ≤ |X n ω|
    exact le_of_lt hω
  have hmeasure : μ ((X n) ⁻¹' F m) = (μ.map (X n)) (F m) :=
    (Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) (hclosed m).measurableSet).symm
  exact (measure_mono hsub).trans ((hmeasure ▸ hn.le))

/-- Ordered variables with a common weak limit differ by a quantity that
    vanishes in probability. -/
theorem ordered_common_limit_gap_vanishes {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X W : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (hle : ∀ n ω, X n ω ≤ W n ω)
    (hX : TendstoInDistribution X atTop Y (fun _ => μ) μ')
    (hW : TendstoInDistribution W atTop Y (fun _ => μ) μ') :
    TendstoInMeasure μ (fun n ω => W n ω - X n ω) atTop 0 :=
  ordered_gap_vanishes_of_tight_and_arctan μ X W hle
    (distribution_limit_tails_tight μ μ' X Y hX)
    (ordered_arctan_gap_vanishes μ μ' X W Y hle hX hW)

#print axioms arctan_gap_bounded_below
#print axioms ordered_gap_probability_bound
#print axioms ordered_gap_vanishes_of_tight_and_arctan
#print axioms distribution_limit_tails_tight
#print axioms ordered_common_limit_gap_vanishes

/-- The probability mass between adjacent interpolating scores is
    negligible at root-n scale. -/
theorem interpolation_neighboring_cdf_gap_vanishes {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (p : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ') :
    let k := interpolationLowerRank p
    let hk : ∀ n, k n ≤ n + 2 := fun n => by
      have h := (interpolation_lower_rank_valid p n).2
      dsimp [k]; omega
    let hk1 : ∀ n, k n + 1 ≤ n + 2 := fun n => (interpolation_lower_rank_valid p n).2
    TendstoInMeasure μ (fun n ω => Real.sqrt (n + 2 : ℕ) *
      (ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω) -
       ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω))) atTop 0 := by
  let k := interpolationLowerRank p
  have hk : ∀ n, k n ≤ n + 2 := fun n => by
    change interpolationLowerRank p n ≤ n + 2
    have h := (interpolation_lower_rank_valid p n).2
    omega
  have hk1 : ∀ n, k n + 1 ≤ n + 2 := fun n => (interpolation_lower_rank_valid p n).2
  let U := fun i ω => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω)
  let A : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n + 2 : ℕ) *
    (kthValue (fun i => U i ω) (Finset.range (n + 2)) (k n) (by simpa using hk n) - p)
  let B : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n + 2 : ℕ) *
    (kthValue (fun i => U i ω) (Finset.range (n + 2)) (k n + 1) (by simpa using hk1 n) - p)
  have hboth := interpolation_neighboring_orders_gaussian_limits μ μ' Z Y p hZ hindep hident hc hp0 hp1 hY
  have hle : ∀ n ω, A n ω ≤ B n ω := by
    intro n ω
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply sub_le_sub_right _ p
    apply kthValue_mono_rank (fun i => U i ω) (Finset.range (n + 2)) (k n) (k n + 1)
      (by simpa using hk n) (by simpa using hk1 n)
    · exact (interpolation_lower_rank_valid p n).1
    · omega
    · omega
  have hgap := ordered_common_limit_gap_vanishes μ μ' A B Y hle hboth.1 hboth.2
  apply TendstoInMeasure.congr_left _ hgap
  intro n
  apply ae_of_all
  intro ω
  simp only [A, B]
  rw [cdf_empirical_order_quantile (μ.map (Z 0)) Z (n + 2) (k n + 1) (hk1 n) (by omega) ω,
    cdf_empirical_order_quantile (μ.map (Z 0)) Z (n + 2) (k n) (hk n)
      (interpolation_lower_rank_valid p n).1 ω]
  ring

#print axioms interpolation_neighboring_cdf_gap_vanishes

/-- A pointwise smaller error also vanishes in probability. -/
theorem dominated_error_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hdom : ∀ n ω, |X n ω| ≤ |Y n ω|)
    (hY : TendstoInMeasure μ Y atTop 0) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε) ?_ ?_
  · intro n
    exact zero_le _
  · intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    exact le_trans hω (hdom n ω)

/-- Interpolating between two ordered scores cannot change the false-alarm
    rate by more than the probability mass between those scores. -/
theorem interpolated_false_alarm_gap_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hZ : AEMeasurable (Z 0) μ) (n k : ℕ)
    (hk : k ≤ n) (hk1 : k + 1 ≤ n) (hkpos : 0 < k) (ω : Ω)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let a := empiricalOrderQuantile Z n k hk ω
    let b := empiricalOrderQuantile Z n (k + 1) hk1 ω
    |μ.real {ω' | (1 - w) * a + w * b < Z 0 ω'} - μ.real {ω' | a < Z 0 ω'}| ≤
      ProbabilityTheory.cdf (μ.map (Z 0)) b - ProbabilityTheory.cdf (μ.map (Z 0)) a := by
  dsimp only
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ
  have h := interpolated_order_cdf_bounds ν Z n k hk hk1 hkpos ω w hw0 hw1
  dsimp only at h
  rw [score_false_alarm_eq_survival μ (Z 0) hZ,
    score_false_alarm_eq_survival μ (Z 0) hZ,
    score_survival_eq_one_sub_cdf ν, score_survival_eq_one_sub_cdf ν]
  rw [abs_of_nonpos (by linarith [h.1])]
  linarith [h.2]

/-- If the neighboring CDF gap is negligible at root-n scale, so is the
    difference between interpolated and lower-order false-alarm rates. -/
theorem interpolated_false_alarm_difference_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hZ : AEMeasurable (Z 0) μ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hk1 : ∀ n, k n + 1 ≤ n + 2)
    (hkp : ∀ n, 0 < k n) (w : ℕ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hgap : TendstoInMeasure μ (fun n ω => Real.sqrt (n + 2 : ℕ) *
      (ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω) -
       ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω))) atTop 0) :
    TendstoInMeasure μ (fun n ω => Real.sqrt (n + 2 : ℕ) *
      (μ.real {ω' | (1 - w n) * empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω +
          w n * empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω < Z 0 ω'} -
       μ.real {ω' | empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω < Z 0 ω'})) atTop 0 := by
  apply dominated_error_vanishes μ _ _ ?_ hgap
  intro n ω
  have h := interpolated_false_alarm_gap_bound μ Z hZ (n + 2) (k n)
    (hk n) (hk1 n) (hkp n) ω (w n) (hw0 n) (hw1 n)
  dsimp only at h
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (n + 2 : ℕ) * _ ≤ Real.sqrt (n + 2 : ℕ) * _ :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ |_| := le_abs_self _

/-- A finite sample order statistic is measurable whenever the scores are. -/
theorem empirical_order_quantile_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) μ)
    (n k : ℕ) (hk : k ≤ n) : AEMeasurable (empiricalOrderQuantile Z n k hk) μ := by
  have hv : AEMeasurable (fun ω i => Z i ω) μ := aemeasurable_pi_lambda _ hZ
  exact (measurable_kthValue (Finset.range n) k (by simpa using hk)).comp_aemeasurable hv

/-- Interpolated empirical false-alarm rates are measurable under the
    ordinary measurability assumption on the scores. -/
theorem interpolated_false_alarm_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ i, AEMeasurable (Z i) μ) (n k : ℕ)
    (hk : k ≤ n) (hk1 : k + 1 ≤ n) (w : ℝ) :
    AEMeasurable (fun ω => μ.real {ω' |
      (1 - w) * empiricalOrderQuantile Z n k hk ω +
       w * empiricalOrderQuantile Z n (k + 1) hk1 ω < Z 0 ω'}) μ := by
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hZ 0)
  have ha := empirical_order_quantile_aemeasurable μ Z hZ n k hk
  have hb := empirical_order_quantile_aemeasurable μ Z hZ n (k + 1) hk1
  have ht : AEMeasurable (fun ω => (1 - w) * empiricalOrderQuantile Z n k hk ω +
      w * empiricalOrderQuantile Z n (k + 1) hk1 ω) μ := (ha.const_mul _).add (hb.const_mul _)
  have hc := (ProbabilityTheory.monotone_cdf ν).measurable.comp_aemeasurable ht
  have hr := (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ)) μ).sub hc
  convert hr using 1
  funext ω
  rw [score_false_alarm_eq_survival μ (Z 0) (hZ 0), score_survival_eq_one_sub_cdf ν]
  rfl

#print axioms empirical_order_quantile_aemeasurable
#print axioms interpolated_false_alarm_aemeasurable

/-- Conditional bridge from an order-statistic limit and a negligible
    interpolation gap to the actual interpolated false-alarm limit. -/
theorem interpolated_false_alarm_limit_of_order_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) μ) (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n + 2) (hk1 : ∀ n, k n + 1 ≤ n + 2)
    (hkp : ∀ n, 0 < k n) (w : ℕ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) (α : ℝ) (Y : Ω' → ℝ)
    (hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n + 2 : ℕ) *
        (kthValue (fun i => ProbabilityTheory.cdf (μ.map (Z 0)) (Z i ω))
          (Finset.range (n + 2)) (k n) (by simpa using hk n) - (1 - α)))
      atTop Y (fun _ => μ) μ')
    (hgap : TendstoInMeasure μ (fun n ω => Real.sqrt (n + 2 : ℕ) *
      (ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω) -
       ProbabilityTheory.cdf (μ.map (Z 0)) (empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω))) atTop 0) :
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (μ.real {ω' | (1 - w n) * empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω +
          w n * empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω < Z 0 ω'} - α))
      atTop (fun ω => -Y ω) (fun _ => μ) μ' := by
  let old : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n + 2 : ℕ) *
    (μ.real {ω' | empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω < Z 0 ω'} - α)
  let new : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n + 2 : ℕ) *
    (μ.real {ω' | (1 - w n) * empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω +
       w n * empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω < Z 0 ω'} - α)
  have hold : TendstoInDistribution old atTop (fun ω => -Y ω) (fun _ => μ) μ' :=
    quantile_false_alarm_limit_of_order_limit μ μ' Z (hZ 0) k hk hkp α Y hlimit
  have hdiff := interpolated_false_alarm_difference_vanishes μ Z (hZ 0) k hk hk1 hkp w hw0 hw1 hgap
  have hrem : TendstoInMeasure μ (new - old) atTop 0 := by
    apply TendstoInMeasure.congr_left _ hdiff
    intro n
    apply ae_of_all
    intro ω
    dsimp [new, old]
    ring
  have hmeas : ∀ n, AEMeasurable (new n) μ := by
    intro n
    exact ((interpolated_false_alarm_aemeasurable μ Z hZ (n + 2) (k n)
      (hk n) (hk1 n) (w n)).sub_const α).const_mul _
  exact transfer_limit_of_negligible_remainder μ μ' old new (fun ω => -Y ω) hold hrem hmeas

/-- The interpolated percentile false-alarm CLT. The weight may be any
    deterministic number in [0,1], including the usual linear percentile weight. -/
theorem interpolated_percentile_false_alarm_gaussian_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (α : ℝ) (w : ℕ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hα0 : 0 < α) (hα1 : α < 1) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hY : HasLaw Y (gaussianReal 0 ((1 - α) * α).toNNReal) μ') :
    let k := interpolationLowerRank (1 - α)
    let hk : ∀ n, k n ≤ n + 2 := fun n => by
      have h := (interpolation_lower_rank_valid (1 - α) n).2
      dsimp [k]; omega
    let hk1 : ∀ n, k n + 1 ≤ n + 2 := fun n => (interpolation_lower_rank_valid (1 - α) n).2
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (μ.real {ω' | (1 - w n) * empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω +
          w n * empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω < Z 0 ω'} - α))
      atTop (fun ω => -Y ω) (fun _ => μ) μ' ∧
    HasLaw (fun ω => -Y ω) (gaussianReal 0 (α * (1 - α)).toNNReal) μ' := by
  let p : ℝ := 1 - α
  let k := interpolationLowerRank p
  have hp0 : 0 < p := sub_pos.mpr hα1
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hk : ∀ n, k n ≤ n + 2 := fun n => by
    change interpolationLowerRank p n ≤ n + 2
    have h := (interpolation_lower_rank_valid p n).2
    omega
  have hk1 : ∀ n, k n + 1 ≤ n + 2 := fun n => (interpolation_lower_rank_valid p n).2
  have hkp : ∀ n, 0 < k n := fun n => (interpolation_lower_rank_valid p n).1
  have hY' : HasLaw Y (gaussianReal 0 (p * (1 - p)).toNNReal) μ' := by
    simpa [p] using hY
  have hlim := transformed_order_gaussian_limit μ μ' Z Y k hk hkp p hZ hindep hident hc
    hp0 hp1 hY' (interpolation_lower_rank_rounding_vanishes p hp0.le hp1)
  have hgap := interpolation_neighboring_cdf_gap_vanishes μ μ' Z Y p hZ hindep hident hc hp0 hp1 hY'
  have hr := interpolated_false_alarm_limit_of_order_limit μ μ' Z (fun i => (hZ i).aemeasurable)
    k hk hk1 hkp w hw0 hw1 α Y hlim hgap
  have hn := gaussianReal_neg hY
  exact ⟨hr, by simpa [Pi.neg_def, mul_comm] using hn⟩

/-- The linear percentile interpolation weight is the fractional part
    of the zero-based index (sample size minus one) times p. -/
noncomputable def linearPercentileWeight (p : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * p - ⌊((n + 1 : ℕ) : ℝ) * p⌋₊

theorem linear_percentile_weight_valid (p : ℝ) (hp0 : 0 ≤ p) (n : ℕ) :
    0 ≤ linearPercentileWeight p n ∧ linearPercentileWeight p n ≤ 1 := by
  unfold linearPercentileWeight
  have h0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
  have hlo := Nat.floor_le h0
  have hhi := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * p)
  constructor <;> linarith

/-- Specialization to the usual linearly interpolated percentile weight. -/
theorem linear_percentile_false_alarm_gaussian_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (α : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hY : HasLaw Y (gaussianReal 0 ((1 - α) * α).toNNReal) μ') :
    let k := interpolationLowerRank (1 - α)
    let hk : ∀ n, k n ≤ n + 2 := fun n => by
      have h := (interpolation_lower_rank_valid (1 - α) n).2
      dsimp [k]; omega
    let hk1 : ∀ n, k n + 1 ≤ n + 2 := fun n => (interpolation_lower_rank_valid (1 - α) n).2
    let w := linearPercentileWeight (1 - α)
    TendstoInDistribution
      (fun n ω => Real.sqrt (n + 2 : ℕ) *
        (μ.real {ω' | (1 - w n) * empiricalOrderQuantile Z (n + 2) (k n) (hk n) ω +
          w n * empiricalOrderQuantile Z (n + 2) (k n + 1) (hk1 n) ω < Z 0 ω'} - α))
      atTop (fun ω => -Y ω) (fun _ => μ) μ' ∧
    HasLaw (fun ω => -Y ω) (gaussianReal 0 (α * (1 - α)).toNNReal) μ' := by
  apply interpolated_percentile_false_alarm_gaussian_limit μ μ' Z Y α (linearPercentileWeight (1 - α))
    hZ hindep hident hc hα0 hα1
  · intro n
    exact (linear_percentile_weight_valid (1 - α) (by linarith) n).1
  · intro n
    exact (linear_percentile_weight_valid (1 - α) (by linarith) n).2
  · exact hY

#print axioms linear_percentile_false_alarm_gaussian_limit

#print axioms linear_percentile_weight_valid

#print axioms interpolated_percentile_false_alarm_gaussian_limit

#print axioms interpolated_false_alarm_limit_of_order_limit
#print axioms interpolated_false_alarm_difference_vanishes
#print axioms dominated_error_vanishes
#print axioms interpolated_false_alarm_gap_bound

#print axioms boundary_indicator_sum_eq_count
#print axioms cdf_event_limit_at_moving_boundary
#print axioms cdf_event_limit_of_distribution_limit
#print axioms interpolated_order_cdf_bounds
#print axioms moving_boundary_count_central_limit_below
#print axioms moving_boundary_count_central_limit_above
#print axioms shrinking_interval_probability
#print axioms shrinking_set_count_vanishes
#print axioms shrinking_binary_count_vanishes
#print axioms normalized_binary_count_mean
#print axioms normalized_binary_count_variance
#print axioms binary_variance
#print axioms scaled_order_statistic_event_iff_count
#print axioms centered_variance_zero_implies_probability_zero
#print axioms empirical_boundary_count_central_limit
#print axioms empirical_binary_count_central_limit
#print axioms cdf_empirical_order_quantile
#print axioms empirical_order_quantile_false_alarm
#print axioms quantile_false_alarm_limit_of_order_limit
end TailTransfer
