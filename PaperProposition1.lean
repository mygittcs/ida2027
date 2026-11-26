import SampleVariance
import Proposition1Quantile
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology
namespace TailTransfer
noncomputable def affineScores {Ω : Type*} (Z : ℕ → Ω → ℝ) (a σ : ℝ) : ℕ → Ω → ℝ :=
  fun i ω => a + σ * Z i ω

theorem sampleAverage_affine {Ω : Type*} (Z : ℕ → Ω → ℝ) (a σ : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    sampleAverage (affineScores Z a σ) n ω = a + σ * sampleAverage Z n ω := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [sampleAverage, affineScores, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  <;> ring

theorem sampleSdUnbiased_affine {Ω : Type*} (Z : ℕ → Ω → ℝ) (a σ : ℝ)
    (hσ : 0 < σ) (n : ℕ) (hn : 1 < n) (ω : Ω) :
    sampleSdUnbiased (affineScores Z a σ) n ω = σ * sampleSdUnbiased Z n ω := by
  have hn0 : n ≠ 0 := by omega
  have havg := sampleAverage_affine Z a σ n hn0 ω
  have heq : (∑ i ∈ Finset.range n,
      (affineScores Z a σ i ω - sampleAverage (affineScores Z a σ) n ω) ^ 2) =
      σ ^ 2 * (∑ i ∈ Finset.range n, (Z i ω - sampleAverage Z n ω) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [havg]
    simp only [affineScores]
    ring
  unfold sampleSdUnbiased
  rw [heq, mul_div_assoc, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs, abs_of_pos hσ]

/-- Standardizing by a positive scale leaves both the fitted false-alarm
    rate and its limiting comparison rate unchanged. -/
theorem affine_borrowed_false_alarm_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (a σ c : ℝ) (hσ : 0 < σ)
    (n : ℕ) (hn : 1 < n) (ω : Ω) :
    μ.real {ω' | sampleAverage (affineScores Z a σ) n ω + c *
      sampleSdUnbiased (affineScores Z a σ) n ω < affineScores Z a σ 0 ω'} =
    μ.real {ω' | sampleAverage Z n ω + c * sampleSdUnbiased Z n ω < Z 0 ω'} ∧
    μ.real {ω' | a + σ * c < affineScores Z a σ 0 ω'} = μ.real {ω' | c < Z 0 ω'} := by
  have hm := sampleAverage_affine Z a σ n (by omega) ω
  have hs := sampleSdUnbiased_affine Z a σ hσ n hn ω
  constructor <;> congr 1 <;> ext ω'
  · simp only [Set.mem_setOf_eq, affineScores]
    rw [hm, hs]
    constructor <;> intro h <;> nlinarith
  · simp only [Set.mem_setOf_eq, affineScores]
    constructor <;> intro h <;> nlinarith

/-- Convergence in distribution is unaffected by deleting the first two
    sample sizes. -/
theorem distribution_limit_unshift_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (hm : ∀ n, AEMeasurable (X n) μ)
    (h : TendstoInDistribution (fun n => X (n + 2)) atTop Y (fun _ => μ) μ') :
    TendstoInDistribution X atTop Y (fun _ => μ) μ' where
  forall_aemeasurable := hm
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := (tendsto_add_atTop_iff_nat 2).mp h.tendsto

/-- Lift a theorem indexed by n+2 to all sample sizes, with an arbitrary
    measurable value for the two unused initial indices. -/
theorem distribution_limit_restore_sample_size {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (h : TendstoInDistribution X atTop Y (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => if n < 2 then 0 else X (n - 2) ω)
      atTop Y (fun _ => μ) μ' := by
  let R : ℕ → Ω → ℝ := fun n ω => if n < 2 then 0 else X (n - 2) ω
  have hm : ∀ n, AEMeasurable (R n) μ := by
    intro n
    by_cases hn : n < 2
    · simpa only [R, if_pos hn] using (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : ℝ)) μ)
    · simpa only [R, if_neg hn] using h.forall_aemeasurable (n - 2)
  apply distribution_limit_unshift_two μ μ' R Y hm
  apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) h
  intro n
  apply ae_of_all
  intro ω
  simp [R]

/-- Borrowed-threshold CLT in the original score units. The first two
    sample sizes are immaterial to the limit and are assigned zero. -/
theorem original_units_borrowed_false_alarm_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (a σ c γ κ : ℝ) (f : ℝ → ℝ)
    (hσ : 0 < σ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hf : Continuous f) (hfi : Integrable f volume) (hpos : ∀ x, 0 ≤ f x)
    (hlaw : μ.map (Z 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    let S := affineScores Z a σ
    TendstoInDistribution
      (fun (n : ℕ) ω => if n < 2 then 0 else Real.sqrt n *
        (μ.real {ω' | sampleAverage S n ω + c * sampleSdUnbiased S n ω < S 0 ω'} -
         μ.real {ω' | a + σ * c < S 0 ω'}))
      atTop (fun ω => Y ω * (-f c)) (fun _ => μ) μ' ∧
    HasLaw (fun ω => Y ω * (-f c))
      (gaussianReal 0 (⟨(f c)^2, sq_nonneg (f c)⟩ *
        (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal)) μ' := by
  let S := affineScores Z a σ
  let old : ℕ → Ω → ℝ := fun n ω => Real.sqrt n *
    (μ.real {ω' | sampleAverage Z n ω + c * sampleSdUnbiased Z n ω < Z 0 ω'} -
      μ.real {ω' | c < Z 0 ω'})
  let new : ℕ → Ω → ℝ := fun n ω => if n < 2 then 0 else Real.sqrt n *
    (μ.real {ω' | sampleAverage S n ω + c * sampleSdUnbiased S n ω < S 0 ω'} -
      μ.real {ω' | a + σ * c < S 0 ω'})
  have ho : TendstoInDistribution old atTop (fun ω => Y ω * (-f c)) (fun _ => μ) μ' :=
    unbiased_borrowed_false_alarm_central_limit μ μ' Z Y c γ κ f h1 h2 h3 h4 m1 m2 m3 m4
      hindep hident hf hfi hpos hlaw hY
  have heq (n : ℕ) (hn : 2 ≤ n) : old n = new n := by
    funext ω
    have h := affine_borrowed_false_alarm_eq μ Z a σ c hσ n (by omega) ω
    simp only [new, if_neg (by omega : ¬ n < 2), old]
    rw [h.1, h.2]
  have hm : ∀ n, AEMeasurable (new n) μ := by
    intro n
    by_cases hn : n < 2
    · simpa only [new, if_pos hn] using (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : ℝ)) μ)
    · rw [← heq n (by omega)]
      exact ho.forall_aemeasurable n
  have he : ∀ᶠ n in atTop, old n = new n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact heq n hn
  exact ⟨distribution_limit_eventually_equal μ μ' old new (fun ω => Y ω * (-f c)) ho hm he,
    false_alarm_gaussian_scaling μ' Y _ (f c) hY⟩

/-- Normalized error of the linearly interpolated percentile on n scores.
    The definition uses zero for n<2, which does not affect the limit. -/
noncomputable def linearPercentileNormalizedError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : n < 2 then 0 else
    let j := n - 2
    let k := interpolationLowerRank (1 - α)
    let hk : k j ≤ j + 2 := by
      change interpolationLowerRank (1 - α) j ≤ j + 2
      have h := (interpolation_lower_rank_valid (1 - α) j).2
      omega
    let hk1 : k j + 1 ≤ j + 2 := (interpolation_lower_rank_valid (1 - α) j).2
    let w := linearPercentileWeight (1 - α) j
    Real.sqrt (j + 2 : ℕ) *
      (μ.real {ω' | (1 - w) * empiricalOrderQuantile Z (j + 2) (k j) hk ω +
        w * empiricalOrderQuantile Z (j + 2) (k j + 1) hk1 ω < Z 0 ω'} - α)

/-- The interpolated percentile limit with the sample size indexed by n. -/
theorem linear_percentile_false_alarm_limit_original_index {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (α : ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : Continuous (fun x => ProbabilityTheory.cdf (μ.map (Z 0)) x))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hY : HasLaw Y (gaussianReal 0 ((1 - α) * α).toNNReal) μ') :
    TendstoInDistribution (linearPercentileNormalizedError μ Z α) atTop
      (fun ω => -Y ω) (fun _ => μ) μ' ∧
    HasLaw (fun ω => -Y ω) (gaussianReal 0 (α * (1 - α)).toNNReal) μ' := by
  have h := linear_percentile_false_alarm_gaussian_limit μ μ' Z Y α hZ hindep hident hc hα0 hα1 hY
  have hr := distribution_limit_restore_sample_size μ μ' _ _ h.1
  refine ⟨?_, h.2⟩
  apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) hr
  intro n
  apply ae_of_all
  intro ω
  simp only [linearPercentileNormalizedError]
  split_ifs <;> rfl

/-- A positive affine change of score units composes the score CDF with
    the inverse affine transformation. -/
theorem cdf_affine_score {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z)
    (a σ x : ℝ) (hσ : 0 < σ) :
    ProbabilityTheory.cdf (μ.map (fun ω => a + σ * Z ω)) x =
      ProbabilityTheory.cdf (μ.map Z) ((x - a) / σ) := by
  have hS : Measurable (fun ω => a + σ * Z ω) := measurable_const.add (hZ.const_mul σ)
  haveI : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  haveI : IsProbabilityMeasure (μ.map (fun ω => a + σ * Z ω)) :=
    Measure.isProbabilityMeasure_map hS.aemeasurable
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  unfold Measure.real
  rw [Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
  have he : (fun ω => a + σ * Z ω) ⁻¹' Set.Iic x = Z ⁻¹' Set.Iic ((x - a) / σ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> nlinarith
  rw [he]

/-- Root-n false-alarm error of the borrowed threshold in original units. -/
noncomputable def originalBorrowedNormalizedError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (a σ c : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if n < 2 then 0 else
    let S := affineScores Z a σ
    Real.sqrt n *
      (μ.real {ω' | sampleAverage S n ω + c * sampleSdUnbiased S n ω < S 0 ω'} -
       μ.real {ω' | a + σ * c < S 0 ω'})

/-- Both false-alarm limits of Proposition 1, in original score units and
    indexed by the sample size n. -/
theorem paper_proposition1_original_units {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Yb Yq : Ω' → ℝ) (a σ c γ κ α : ℝ) (f : ℝ → ℝ)
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hZ : ∀ i, Measurable (Z i))
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hf : Continuous f) (hfi : Integrable f volume) (hpos : ∀ x, 0 ≤ f x)
    (hlaw : μ.map (Z 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hYb : HasLaw Yb (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ')
    (hYq : HasLaw Yq (gaussianReal 0 ((1 - α) * α).toNNReal) μ') :
    let S := affineScores Z a σ
    TendstoInDistribution (originalBorrowedNormalizedError μ Z a σ c) atTop
      (fun ω => Yb ω * (-f c)) (fun _ => μ) μ' ∧
    0 ≤ 1 + c * γ + c ^ 2 * (κ - 1) / 4 ∧
    HasLaw (fun ω => Yb ω * (-f c))
      (gaussianReal 0 (((f c)^2) *
        (1 + c * γ + c ^ 2 * (κ - 1) / 4)).toNNReal) μ' ∧
    TendstoInDistribution (linearPercentileNormalizedError μ S α) atTop
      (fun ω => -Yq ω) (fun _ => μ) μ' ∧
    HasLaw (fun ω => -Yq ω) (gaussianReal 0 (α * (1 - α)).toNNReal) μ' := by
  let S := affineScores Z a σ
  have hS : ∀ i, Measurable (S i) := fun i => measurable_const.add ((hZ i).const_mul σ)
  have haff : Measurable (fun x : ℝ => a + σ * x) := by fun_prop
  have hi : iIndepFun S μ := hindep.comp (fun _ => fun x => a + σ * x) (fun _ => haff)
  have hid : ∀ i, IdentDistrib (S i) (S 0) μ μ := fun i => (hident i).comp haff
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hZ 0).aemeasurable
  have hcF : Continuous (fun x => ProbabilityTheory.cdf ν x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (probability_cdf_has_derivative ν f x hf hfi hpos hlaw).continuousAt
  have hcS : Continuous (fun x => ProbabilityTheory.cdf (μ.map (S 0)) x) := by
    have hinv : Continuous (fun x : ℝ => (x - a) / σ) := by fun_prop
    have h := hcF.comp hinv
    convert h using 1
    funext x
    exact cdf_affine_score μ (Z 0) (hZ 0) a σ x hσ
  have hb := original_units_borrowed_false_alarm_limit μ μ' Z Yb a σ c γ κ f hσ h1 h2 h3 h4
    m1 m2 m3 m4 hindep hident hf hfi hpos hlaw hYb
  have hq := linear_percentile_false_alarm_limit_original_index μ μ' S Yq α hS hi hid hcS hα0 hα1 hYq
  have hpsi := influence_memLp_of_moments μ (Z 0) c h1 h2 h4
  have hv : 0 ≤ 1 + c * γ + c ^ 2 * (κ - 1) / 4 := by
    rw [← influence_variance μ (Z 0) c γ κ h1 h2 h3 h4 hpsi m1 m2 m3 m4]
    exact variance_nonneg _ μ
  have hblaw : HasLaw (fun ω => Yb ω * (-f c))
      (gaussianReal 0 (((f c)^2) * (1 + c * γ + c ^ 2 * (κ - 1) / 4)).toNNReal) μ' := by
    rw [Real.toNNReal_mul (sq_nonneg (f c)), Real.toNNReal_of_nonneg (sq_nonneg (f c))]
    exact hb.2
  exact ⟨hb.1, hv, hblaw, hq.1, hq.2⟩

#print axioms paper_proposition1_original_units

#print axioms cdf_affine_score

#print axioms linear_percentile_false_alarm_limit_original_index

#print axioms original_units_borrowed_false_alarm_limit

#print axioms distribution_limit_unshift_two
#print axioms distribution_limit_restore_sample_size

#print axioms affine_borrowed_false_alarm_eq

#print axioms sampleAverage_affine
#print axioms sampleSdUnbiased_affine
end TailTransfer
