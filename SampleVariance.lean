import Proposition1

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

namespace TailTransfer

/-- Sum of squared deviations expressed using the first two raw moments. -/
theorem sum_centered_squares (z : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) :
    let a := (∑ i ∈ Finset.range n, z i) / (n : ℝ)
    (∑ i ∈ Finset.range n, (z i - a) ^ 2) =
      (∑ i ∈ Finset.range n, z i ^ 2) - (n : ℝ) * a ^ 2 := by
  dsimp only
  let a : ℝ := (∑ i ∈ Finset.range n, z i) / (n : ℝ)
  have hsum : (∑ i ∈ Finset.range n, z i) = (n : ℝ) * a := by
    dsimp [a]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  calc
    (∑ i ∈ Finset.range n, (z i - a) ^ 2) =
        ∑ i ∈ Finset.range n, (z i ^ 2 - (2 * a) * z i + a ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i ∈ Finset.range n, z i ^ 2) - (n : ℝ) * a ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      ring

/-- The usual n-1 sample standard deviation equals the n-divisor
    standard deviation times its exact finite-sample correction. -/
theorem unbiased_sd_eq_scaled {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (hn : 1 < n) (ω : Ω) :
    Real.sqrt ((∑ i ∈ Finset.range n, (Z i ω - sampleAverage Z n ω) ^ 2) /
        ((n : ℝ) - 1)) =
      Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * sampleSd Z n ω := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnm : (n : ℝ) - 1 > 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hcor : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg n) hnm.le
  unfold sampleSd
  rw [← Real.sqrt_mul hcor]
  congr 1
  have hs := sum_centered_squares (fun i => Z i ω) n hn0
  dsimp only at hs
  simp only [sampleAverage, sampleSd, sampleSecond]
  rw [hs]
  field_simp
  <;> ring

/-- The sample-standard-deviation correction is negligible at root-n scale. -/
theorem unbiased_sd_factor_root_n_tends_zero :
    Tendsto (fun n : ℕ => Real.sqrt n *
      (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - 1)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hnat
  have hinv : Tendsto (fun n : ℕ => (((n : ℝ) - 1)⁻¹)) atTop (𝓝 0) :=
    hsub.inv_tendsto_atTop
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) + (((n : ℝ) - 1)⁻¹)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hinv
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hden : (n : ℝ) - 1 ≠ 0 := by
      have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    field_simp
    <;> ring
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hfrac : Tendsto (fun n : ℕ =>
      ((n : ℝ) / ((n : ℝ) - 1)) /
        (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + 1)) atTop (𝓝 ((1 : ℝ) / 2)) := by
    have h := hratio.div (hsqrt.add_const 1) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    simpa only [Pi.div_apply, Pi.add_apply, one_add_one_eq_two] using h
  have hsqrtinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hnat).inv_tendsto_atTop
  have hprod : Tendsto (fun n : ℕ =>
      (((n : ℝ) / ((n : ℝ) - 1)) /
        (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + 1)) * (Real.sqrt (n : ℝ))⁻¹)
      atTop (𝓝 0) := by simpa using hfrac.mul hsqrtinv
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnr : (n : ℝ) ≠ 0 := by linarith
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hrat : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg n) (by linarith)
  have hrden : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + 1 ≠ 0 := by positivity
  have hsqr : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hratq := Real.sq_sqrt hrat
  set r : ℝ := Real.sqrt (n : ℝ)
  set q : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  change ((n : ℝ) / ((n : ℝ) - 1)) / (q + 1) * r⁻¹ = r * (q - 1)
  have hq : q ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := hratq
  have hr : r ^ 2 = (n : ℝ) := hsqr
  have hident (N r q : ℝ) (hN : N - 1 ≠ 0) (hr : r ≠ 0) (hq : q + 1 ≠ 0)
      (hr2 : r ^ 2 = N) (hq2 : q ^ 2 = N / (N - 1)) :
      (N / (N - 1)) / (q + 1) * r⁻¹ = r * (q - 1) := by
    have hq' : q ^ 2 * (N - 1) = N := by
      apply (eq_div_iff hN).mp
      exact hq2
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (q - 1)) (sq_nonneg r)]
  exact hident n r q hden hs hrden hr hq

noncomputable def sampleSdUnbiased {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt ((∑ i ∈ Finset.range n, (Z i ω - sampleAverage Z n ω) ^ 2) / ((n : ℝ) - 1))

/-- The empirical n-divisor standard deviation converges almost surely to
    one for standardized i.i.d. scores. -/
theorem sample_sd_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleSd Z n ω) atTop (𝓝 1) := by
  filter_upwards [sample_moments_consistent μ Z h1 h2 m1 m2 hindep hident] with ω h
  have hv := h.2.sub (h.1.pow 2)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hv
  simpa [sampleSd, sampleAverage, sampleSecond, Function.comp_def] using hs

/-- Using n-1 instead of n changes the empirical standard deviation by
    o_p(n^-1/2), under the paper's independent-score assumptions. -/
theorem unbiased_sd_difference_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      (sampleSdUnbiased Z n ω - sampleSd Z n ω)) atTop 0 := by
  have hmeas : ∀ (n : ℕ), AEStronglyMeasurable (fun ω => Real.sqrt n *
      (sampleSdUnbiased Z n ω - sampleSd Z n ω)) μ := by
    intro n
    have ha : AEMeasurable (sampleAverage Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _
    have hb : AEMeasurable (sampleSecond Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst.pow_const 2)).div_const _
    have hd : AEMeasurable (sampleSd Z n) μ :=
      Real.continuous_sqrt.measurable.comp_aemeasurable (hb.sub (ha.pow_const 2))
    have hu : AEMeasurable (sampleSdUnbiased Z n) μ := by
      apply Real.continuous_sqrt.measurable.comp_aemeasurable
      apply AEMeasurable.div_const
      apply Finset.aemeasurable_fun_sum
      intro i _
      exact ((hident i).aemeasurable_fst.sub ha).pow_const 2
    exact ((hu.sub hd).const_mul _).aestronglyMeasurable
  apply tendstoInMeasure_of_tendsto_ae hmeas
  filter_upwards [sample_sd_consistent μ Z h1 h2 m1 m2 hindep hident] with ω hs
  have hprod := unbiased_sd_factor_root_n_tends_zero.mul hs
  have hprod0 : Tendsto (fun n : ℕ =>
      (Real.sqrt n * (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - 1)) * sampleSd Z n ω)
      atTop (𝓝 0) := by simpa using hprod
  apply hprod0.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [show sampleSdUnbiased Z n ω = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * sampleSd Z n ω by
    exact unbiased_sd_eq_scaled Z n (by omega) ω]
  ring

/-- The actual n-1 sample standard deviation is measurable. -/
theorem sampleSdUnbiased_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) μ) (n : ℕ) :
    AEMeasurable (sampleSdUnbiased Z n) μ := by
  have ha : AEMeasurable (sampleAverage Z n) μ :=
    (Finset.aemeasurable_fun_sum _ (fun i _ => hZ i)).div_const _
  apply Real.continuous_sqrt.measurable.comp_aemeasurable
  apply AEMeasurable.div_const
  apply Finset.aemeasurable_fun_sum
  intro i _
  exact ((hZ i).sub ha).pow_const 2

/-- The same threshold CLT holds for the n-1 standard deviation used by
    the experiments. -/
theorem unbiased_sample_threshold_central_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c γ κ : ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n *
        (sampleAverage Z n ω + c * sampleSdUnbiased Z n ω - c))
      atTop Y (fun _ => μ) μ' := by
  let old : ℕ → Ω → ℝ := fun n ω => Real.sqrt n * (sampleThreshold Z c n ω - c)
  let new : ℕ → Ω → ℝ := fun n ω => Real.sqrt n *
    (sampleAverage Z n ω + c * sampleSdUnbiased Z n ω - c)
  let diff : ℕ → Ω → ℝ := fun n ω => Real.sqrt n *
    (sampleSdUnbiased Z n ω - sampleSd Z n ω)
  have hold : TendstoInDistribution old atTop Y (fun _ => μ) μ' :=
    sample_threshold_central_limit μ μ' Z Y c γ κ h1 h2 h3 h4 m1 m2 m3 m4 hindep hident hY
  have hdiff : TendstoInMeasure μ diff atTop 0 :=
    unbiased_sd_difference_vanishes μ Z h1 h2 m1 m2 hindep hident
  have hdiffm : ∀ n, AEMeasurable (diff n) μ := by
    intro n
    have hu := sampleSdUnbiased_aemeasurable μ Z (fun i => (hident i).aemeasurable_fst) n
    have ha : AEMeasurable (sampleAverage Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _
    have hb : AEMeasurable (sampleSecond Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst.pow_const 2)).div_const _
    have hd : AEMeasurable (sampleSd Z n) μ :=
      Real.continuous_sqrt.measurable.comp_aemeasurable (hb.sub (ha.pow_const 2))
    exact (hu.sub hd).const_mul _
  have hscaled := const_mul_vanishes_in_probability μ diff c hdiff hdiffm
  have hgap : TendstoInMeasure μ (new - old) atTop 0 := by
    apply TendstoInMeasure.congr_left _ hscaled
    intro n
    apply ae_of_all
    intro ω
    dsimp [new, old, diff, sampleThreshold, sampleAverage, sampleSd, sampleSecond]
    ring
  have hnewm : ∀ n, AEMeasurable (new n) μ := by
    intro n
    have ha : AEMeasurable (sampleAverage Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _
    have hu := sampleSdUnbiased_aemeasurable μ Z (fun i => (hident i).aemeasurable_fst) n
    exact ((ha.add (hu.const_mul c)).sub_const c).const_mul _
  exact transfer_limit_of_negligible_remainder μ μ' old new Y hold hgap hnewm

/-- The finite-sample standard-deviation correction tends to one. -/
theorem unbiased_sd_factor_tends_one :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hnat).inv_tendsto_atTop
  have hprod := unbiased_sd_factor_root_n_tends_zero.mul hinv
  have hdiff : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - 1)
      atTop (𝓝 0) := by
    apply (by simpa using hprod : Tendsto (fun n : ℕ =>
      (Real.sqrt n * (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - 1)) *
        (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n by omega)
    field_simp
  have h := hdiff.add_const 1
  simpa only [sub_add_cancel, zero_add] using h

/-- The n-1 sample standard deviation is strongly consistent. -/
theorem unbiased_sd_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleSdUnbiased Z n ω) atTop (𝓝 1) := by
  filter_upwards [sample_sd_consistent μ Z h1 h2 m1 m2 hindep hident] with ω hsd
  have ht := unbiased_sd_factor_tends_one.mul hsd
  have ht' : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
      sampleSd Z n ω) atTop (𝓝 1) := by simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (unbiased_sd_eq_scaled Z n (by omega) ω).symm

/-- The paper's borrowed-threshold false-alarm limit also holds for the
    n-1 sample standard deviation used by the experiments. -/
theorem unbiased_borrowed_false_alarm_central_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c γ κ : ℝ) (f : ℝ → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hf : Continuous f) (hfi : Integrable f volume) (hpos : ∀ x, 0 ≤ f x)
    (hlaw : μ.map (Z 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n *
        (μ.real {ω' | sampleAverage Z n ω + c * sampleSdUnbiased Z n ω < Z 0 ω'} -
          μ.real {ω' | c < Z 0 ω'}))
      atTop (fun ω => Y ω * (-f c)) (fun _ => μ) μ' := by
  let T : ℕ → Ω → ℝ := fun n ω => sampleAverage Z n ω + c * sampleSdUnbiased Z n ω
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hident 0).aemeasurable_fst
  have hF : Continuous (fun y => ProbabilityTheory.cdf ν y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (probability_cdf_has_derivative ν f y hf hfi hpos hlaw).continuousAt
  have hderiv : HasDerivAt (fun x => 1 - ProbabilityTheory.cdf ν x) (-f c) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).sub
      (probability_cdf_has_derivative ν f c hf hfi hpos hlaw)
  have htae : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 c) := by
    filter_upwards [sample_moments_consistent μ Z h1 h2 m1 m2 hindep hident,
      unbiased_sd_consistent μ Z h1 h2 m1 m2 hindep hident] with ω hm hs
    have ha : Tendsto (fun n => sampleAverage Z n ω) atTop (𝓝 0) := by
      simpa [sampleAverage] using hm.1
    have hc := ha.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul hs)
    simpa [T] using hc
  have htm : ∀ n, AEStronglyMeasurable (T n) μ := by
    intro n
    have ha : AEMeasurable (sampleAverage Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _
    have hs := sampleSdUnbiased_aemeasurable μ Z (fun i => (hident i).aemeasurable_fst) n
    exact (ha.add (hs.const_mul c)).aestronglyMeasurable
  have hlim := unbiased_sample_threshold_central_limit μ μ' Z Y c γ κ
    h1 h2 h3 h4 m1 m2 m3 m4 hindep hident hY
  have hdelta := delta_method_of_continuous_risk μ μ' T (fun (n : ℕ) => Real.sqrt n)
    Y (fun x => 1 - ProbabilityTheory.cdf ν x) c (-f c)
    (continuous_const.sub hF) hderiv htm htae hlim
  convert hdelta using 1
  funext n ω
  have hsurv (τ : ℝ) : μ.real {ω' | τ < Z 0 ω'} = 1 - ProbabilityTheory.cdf ν τ := by
    rw [score_false_alarm_eq_survival μ (Z 0) (hident 0).aemeasurable_fst τ]
    exact score_survival_eq_one_sub_cdf ν τ
  rw [hsurv, hsurv]

#print axioms unbiased_borrowed_false_alarm_central_limit

#print axioms unbiased_sd_factor_tends_one
#print axioms unbiased_sd_consistent

#print axioms sampleSdUnbiased_aemeasurable
#print axioms unbiased_sample_threshold_central_limit

#print axioms sample_sd_consistent
#print axioms unbiased_sd_difference_vanishes

#print axioms unbiased_sd_factor_root_n_tends_zero

#print axioms unbiased_sd_eq_scaled
#print axioms sum_centered_squares
end TailTransfer
