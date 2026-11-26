import TailTransfer
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology
open scoped Interval

namespace TailTransfer

set_option maxHeartbeats 1000000

noncomputable def influence (c z : ℝ) : ℝ := z + (c / 2) * (z ^ 2 - 1)

/-- The standardized mean-plus-standard-deviation threshold. -/
noncomputable def sampleThreshold {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) + c *
    Real.sqrt ((∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ) -
      ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) ^ 2)

noncomputable def sampleAverage {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)

noncomputable def sampleSecond {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ)

noncomputable def sampleSd {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (sampleSecond Z n ω - (sampleAverage Z n ω) ^ 2)

/-- Exact linearization of the standardized sample threshold.  Here `a` is
    the sample mean and `b` is the sample second raw moment. -/
theorem threshold_linearization_identity (a b c : ℝ) (hvar : 0 ≤ b - a ^ 2) :
    a + c * Real.sqrt (b - a ^ 2) - c =
      a + (c / 2) * (b - 1) -
        (c / 2) * (a ^ 2 + (Real.sqrt (b - a ^ 2) - 1) ^ 2) := by
  have hs := Real.sq_sqrt hvar
  have h : Real.sqrt (b - a ^ 2) - 1 =
      ((b - 1) - (a ^ 2 + (Real.sqrt (b - a ^ 2) - 1) ^ 2)) / 2 := by
    nlinarith [hs]
  calc
    a + c * Real.sqrt (b - a ^ 2) - c =
        a + c * (Real.sqrt (b - a ^ 2) - 1) := by ring
    _ = a + c * (((b - 1) - (a ^ 2 + (Real.sqrt (b - a ^ 2) - 1) ^ 2)) / 2) :=
      congrArg (fun x : ℝ => a + c * x) h
    _ = _ := by ring

/-- Algebraic decomposition used to bound the scaled nonlinear remainder. -/
theorem scaled_remainder_decomposition (a b w : ℝ) (hvar : 0 ≤ b - a ^ 2) :
    let d := Real.sqrt (b - a ^ 2)
    w * (a ^ 2 + (d - 1) ^ 2) =
      (w * a) * a + (w * (b - 1)) * ((d - 1) / (d + 1)) -
        (w * a) * (a * ((d - 1) / (d + 1))) := by
  dsimp only
  have hd : Real.sqrt (b - a ^ 2) + 1 ≠ 0 := by positivity
  have hb : b = Real.sqrt (b - a ^ 2) ^ 2 + a ^ 2 := by
    nlinarith [Real.sq_sqrt hvar]
  have halg (a b w d : ℝ) (hb : b = d ^ 2 + a ^ 2) (hd : d + 1 ≠ 0) :
      w * (a ^ 2 + (d - 1) ^ 2) =
        (w * a) * a + (w * (b - 1)) * ((d - 1) / (d + 1)) -
          (w * a) * (a * ((d - 1) / (d + 1))) := by
    rw [hb]
    field_simp
    ring
  exact halg a b w _ hb hd

/-- The linear term is exactly the empirical average of the influence function. -/
theorem empirical_influence_identity (z : ℕ → ℝ) (n : ℕ) (c : ℝ) (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, influence c (z i)) / (n : ℝ) =
      (∑ i ∈ Finset.range n, z i) / (n : ℝ) + (c / 2) *
        ((∑ i ∈ Finset.range n, z i ^ 2) / (n : ℝ) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [influence, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- The actual empirical variance is nonnegative for every sample, including
    the empty sample under Lean's division-by-zero convention. -/
theorem empirical_variance_nonnegative (z : ℕ → ℝ) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range n, z i ^ 2) / (n : ℝ) -
      ((∑ i ∈ Finset.range n, z i) / (n : ℝ)) ^ 2 := by
  apply sub_nonneg.mpr
  simpa using (sum_div_card_sq_le_sum_sq_div_card
    (s := Finset.range n) (f := z))

/-- Exact expansion of the actual sample threshold as its empirical
    influence-function average plus an explicit remainder. -/
theorem empirical_threshold_expansion (z : ℕ → ℝ) (n : ℕ) (c : ℝ) (hn : n ≠ 0) :
    let a := (∑ i ∈ Finset.range n, z i) / (n : ℝ)
    let b := (∑ i ∈ Finset.range n, z i ^ 2) / (n : ℝ)
    a + c * Real.sqrt (b - a ^ 2) - c =
      (∑ i ∈ Finset.range n, influence c (z i)) / (n : ℝ) -
        (c / 2) * (a ^ 2 + (Real.sqrt (b - a ^ 2) - 1) ^ 2) := by
  dsimp only
  rw [threshold_linearization_identity _ _ _ (empirical_variance_nonnegative z n)]
  rw [empirical_influence_identity z n c hn]

/-- The two standard normalizations of a centered sample mean agree. -/
theorem sqrt_mean_normalization (n : ℕ) (s m : ℝ) :
    Real.sqrt n * (s / n - m) = (Real.sqrt n)⁻¹ * (s - n * m) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hr : Real.sqrt (n : ℝ) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    have hs : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := by
      symm
      exact Real.sq_sqrt (Nat.cast_nonneg n)
    have halg (N r s m : ℝ) (hN : N = r ^ 2) (hr : r ≠ 0) :
        r * (s / N - m) = r⁻¹ * (s - N * m) := by
      rw [hN]
      field_simp
    exact halg n _ s m hs hr

/-- The one-dimensional CLT applied to the actual centered sample mean. -/
theorem sample_average_central_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hX : MemLp (X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (Var[X 0; μ]).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (sampleAverage X n ω - ∫ ω, X 0 ω ∂μ))
      atTop Y (fun _ => μ) μ' := by
  have hc := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := X) (Y := Y) (P := μ) (P' := μ') hY hX hindep hident
  apply TendstoInDistribution.congr _ (Filter.EventuallyEq.rfl) hc
  intro n
  apply Filter.EventuallyEq.of_eq
  funext ω
  exact (sqrt_mean_normalization n _ _).symm

/-- Under the paper's i.i.d. moment assumptions the sample mean and
    second raw moment converge almost surely to zero and one. -/
theorem sample_moments_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hint1 : Integrable (Z 0) μ) (hint2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ)) atTop (𝓝 1) := by
  have hi1 : Pairwise (fun i j => IndepFun (Z i) (Z j) μ) := fun _ _ hij => hindep.indepFun hij
  have hsquare : iIndepFun (fun i ω => Z i ω ^ 2) μ := by
    convert hindep.comp (fun (_ : ℕ) (x : ℝ) => x ^ 2) (by intro i; fun_prop) using 1
  have hi2 : Pairwise (fun i j => IndepFun (fun ω => Z i ω ^ 2) (fun ω => Z j ω ^ 2) μ) :=
    fun _ _ hij => hsquare.indepFun hij
  have hid2 : ∀ i, IdentDistrib (fun ω => Z i ω ^ 2) (fun ω => Z 0 ω ^ 2) μ μ := by
    intro i
    exact (hident i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
  have ha := strong_law_ae_real Z hint1 hi1 hident
  have hb := strong_law_ae_real (fun i ω => Z i ω ^ 2) hint2 hi2 hid2
  filter_upwards [ha, hb] with ω ha hb
  exact ⟨by simpa [m1] using ha, by simpa [m2] using hb⟩

/-- The actual standardized mean-plus-standard-deviation threshold is
    strongly consistent for its population value. -/
theorem sample_threshold_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (c : ℝ)
    (hint1 : Integrable (Z 0) μ) (hint2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) + c *
        Real.sqrt ((∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ) -
          ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) ^ 2)) atTop (𝓝 c) := by
  filter_upwards [sample_moments_consistent μ Z hint1 hint2 m1 m2 hindep hident] with ω h
  have hv := h.2.sub (h.1.pow 2)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hv
  have ht := h.1.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul hs)
  simpa using ht

/-- The empirical threshold is measurable whenever its scores are. -/
theorem sample_threshold_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (c : ℝ)
    (hZ : ∀ i, AEMeasurable (Z i) μ) (n : ℕ) :
    AEMeasurable (fun ω =>
      (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) + c *
        Real.sqrt ((∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ) -
          ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) ^ 2)) μ := by
  have ha : AEMeasurable (fun ω => (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) μ :=
    (Finset.aemeasurable_fun_sum _ (fun i _ => hZ i)).div_const _
  have hb : AEMeasurable (fun ω => (∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ)) μ :=
    (Finset.aemeasurable_fun_sum _ (fun i _ => (hZ i).pow_const 2)).div_const _
  exact ha.add ((Real.continuous_sqrt.measurable.comp_aemeasurable (hb.sub (ha.pow_const 2))).const_mul c)

/-- The influence function has zero mean for a standardized score. -/
theorem influence_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (c : ℝ)
    (h1 : Integrable Z μ) (h2 : Integrable (fun ω => Z ω ^ 2) μ)
    (m1 : (∫ ω, Z ω ∂μ) = 0) (m2 : (∫ ω, Z ω ^ 2 ∂μ) = 1) :
    (∫ ω, influence c (Z ω) ∂μ) = 0 := by
  have hadd := integral_add h1 ((h2.sub (integrable_const (1 : ℝ))).const_mul (c / 2))
  simp only [Pi.sub_apply] at hadd
  unfold influence
  rw [hadd]
  rw [integral_const_mul, integral_sub h2 (integrable_const (1 : ℝ))]
  simp [integral_const, m1, m2]

/-- The fourth-moment condition supplies square integrability of the
    influence function; it need not be assumed separately. -/
theorem influence_memLp_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (c : ℝ)
    (h1 : Integrable Z μ) (h2 : Integrable (fun ω => Z ω ^ 2) μ)
    (h4 : Integrable (fun ω => Z ω ^ 4) μ) :
    MemLp (fun ω => influence c (Z ω)) 2 μ := by
  have hz : MemLp Z 2 μ := (memLp_two_iff_integrable_sq h1.1).2 h2
  have hz2 : MemLp (fun ω => Z ω ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq h2.1).2
    simpa [← pow_mul] using h4
  have hc : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const 1
  have h := hz.add ((hz2.sub hc).const_mul (c / 2))
  simpa [influence, Pi.add_apply, Pi.sub_apply] using h

/-- The variance of the influence function equals the polynomial appearing
    in Proposition 1 under explicit fourth-moment integrability assumptions. -/
theorem influence_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (c γ κ : ℝ)
    (h1 : Integrable Z μ) (h2 : Integrable (fun ω => Z ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z ω ^ 3) μ) (h4 : Integrable (fun ω => Z ω ^ 4) μ)
    (hpsi : MemLp (fun ω => influence c (Z ω)) 2 μ)
    (m1 : (∫ ω, Z ω ∂μ) = 0) (m2 : (∫ ω, Z ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z ω ^ 4 ∂μ) = κ) :
    Var[fun ω => influence c (Z ω); μ] = 1 + c * γ + c ^ 2 * (κ - 1) / 4 := by
  rw [variance_eq_integral hpsi.1.aemeasurable]
  rw [influence_mean_zero μ Z c h1 h2 m1 m2]
  simpa [influence] using influence_second_moment μ Z c γ κ h1 h2 h3 h4 m1 m2 m3 m4

/-- The linearized estimator satisfies the central limit theorem.  This is
    not yet a proof that the actual sample-standard-deviation estimator has
    this linearization. -/
theorem influence_central_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c γ κ : ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (hpsi : MemLp (fun ω => influence c (Z 0 ω)) 2 μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun (fun i ω => influence c (Z i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => influence c (Z i ω))
      (fun ω => influence c (Z 0 ω)) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, influence c (Z k ω))
      atTop Y (fun _ => μ) μ' := by
  have hv := influence_variance μ (Z 0) c γ κ h1 h2 h3 h4 hpsi m1 m2 m3 m4
  have hy : HasLaw Y (gaussianReal 0 (Var[fun ω => influence c (Z 0 ω); μ]).toNNReal) μ' := by
    rw [hv]
    exact hY
  have hc := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i ω => influence c (Z i ω)) (Y := Y) (P := μ) (P' := μ')
    hy hpsi hindep hident
  simpa [influence_mean_zero μ (Z 0) c h1 h2 m1 m2] using hc

/-- The linearized central limit theorem follows from i.i.d. scores and the
    stated moment conditions, without separate i.i.d. assumptions on the
    transformed scores. -/
theorem influence_central_limit_of_iid {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c γ κ : ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, influence c (Z k ω))
      atTop Y (fun _ => μ) μ' := by
  have hm : Measurable (influence c) := by
    unfold influence
    fun_prop
  have hi : iIndepFun (fun i ω => influence c (Z i ω)) μ :=
    hindep.comp (fun _ => influence c) (fun _ => hm)
  have hid : ∀ i, IdentDistrib (fun ω => influence c (Z i ω))
      (fun ω => influence c (Z 0 ω)) μ μ := fun i => (hident i).comp hm
  exact influence_central_limit μ μ' Z Y c γ κ h1 h2 h3 h4
    (influence_memLp_of_moments μ (Z 0) c h1 h2 h4) m1 m2 m3 m4 hi hid hY

/-- Slutsky's step, stated separately so the still-unproved probabilistic
    negligibility of the concrete remainder is explicit. -/
theorem transfer_limit_of_negligible_remainder {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (linear actual : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hlinear : TendstoInDistribution linear atTop Y (fun _ => μ) μ')
    (hrem : TendstoInMeasure μ (actual - linear) atTop 0)
    (hactual : ∀ n, AEMeasurable (actual n) μ) :
    TendstoInDistribution actual atTop Y (fun _ => μ) μ' :=
  tendstoInDistribution_of_tendstoInMeasure_sub actual Y hlinear hrem hactual

/-- Convergence in distribution to zero implies convergence in probability
    to zero.  This is the constant-limit converse needed for Slutsky's
    theorem when bounding the concrete threshold remainder. -/
theorem inMeasure_zero_of_inDistribution_zero {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (X : ℕ → Ω → ℝ)
    (hX : TendstoInDistribution X atTop (fun _ : Ω' => (0 : ℝ)) (fun _ => μ) μ') :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let C : Set ℝ := {x | ε ≤ ‖x‖}
  have hclosed : IsClosed C := isClosed_le continuous_const continuous_norm
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hclosed
  have hlim' : Filter.limsup (fun n => μ {ω | ε ≤ ‖X n ω‖}) atTop ≤ 0 := by
    convert hlim using 1
    · congr 1
      funext n
      change μ {ω | ε ≤ ‖X n ω‖} = (μ.map (X n)) C
      rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) hclosed.measurableSet]
      rfl
    · change (0 : ENNReal) = (μ'.map (fun _ : Ω' => (0 : ℝ))) C
      rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hclosed.measurableSet]
      simp [C, not_le_of_gt hε]
  have hb : ∀ δ : ENNReal, 0 < δ → ∀ᶠ n in atTop, μ {ω | ε ≤ ‖X n ω‖} < δ :=
    (Filter.limsup_le_iff).mp hlim'
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb δ hδ)
  exact ⟨N, fun n hn => by simpa only [Pi.zero_apply, sub_zero] using (hN n hn).le⟩

/-- A distributionally convergent sequence multiplied by a sequence that
    vanishes in probability itself vanishes in probability. -/
theorem product_vanishes_of_distribution_and_probability {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (X Y : ℕ → Ω → ℝ) (V : Ω' → ℝ)
    (hX : TendstoInDistribution X atTop V (fun _ => μ) μ')
    (hY : TendstoInMeasure μ Y atTop 0) (hYm : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop 0 := by
  have hp := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (c := (0 : ℝ)) (by fun_prop) hY hYm
  have hp0 : TendstoInDistribution (fun n ω => X n ω * Y n ω) atTop
      (fun _ : Ω' => (0 : ℝ)) (fun _ => μ) μ' := by
    simpa using hp
  exact inMeasure_zero_of_inDistribution_zero μ μ' _ hp0

/-- Sums of two measurable sequences converging to zero in probability
    also converge to zero in probability. -/
theorem sum_vanishes_in_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : ℕ → Ω → ℝ)
    (hX : TendstoInMeasure μ X atTop 0) (hY : TendstoInMeasure μ Y atTop 0)
    (hXm : ∀ n, AEMeasurable (X n) μ) (hYm : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop 0 := by
  have hd : TendstoInDistribution X atTop (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ :=
    hX.tendstoInDistribution_of_aemeasurable hXm (by fun_prop)
  have hsum := hd.add_of_tendstoInMeasure_const (c := (0 : ℝ)) hY hYm
  have hsum0 : TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop
      (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ := by simpa using hsum
  exact inMeasure_zero_of_inDistribution_zero μ μ _ hsum0

/-- Scaling by a fixed constant preserves convergence to zero in
    probability. -/
theorem const_mul_vanishes_in_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (c : ℝ)
    (hX : TendstoInMeasure μ X atTop 0) (hXm : ∀ n, AEMeasurable (X n) μ) :
    TendstoInMeasure μ (fun n ω => c * X n ω) atTop 0 := by
  have hd : TendstoInDistribution X atTop (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ :=
    hX.tendstoInDistribution_of_aemeasurable hXm (by fun_prop)
  have hd' := hd.continuous_comp (g := fun x : ℝ => c * x) (by fun_prop)
  have hz : TendstoInDistribution (fun n ω => c * X n ω) atTop
      (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ := by simpa [Function.comp_def] using hd'
  exact inMeasure_zero_of_inDistribution_zero μ μ _ hz

/-- If the first two sample moments are consistent and their root-n errors
    have distributional limits, the standard-deviation remainder vanishes
    at root-n scale. -/
theorem standardized_remainder_vanishes {Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (A B : ℕ → Ω → ℝ) (U : Ω₁ → ℝ) (V : Ω₂ → ℝ)
    (hmA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hmB : ∀ n, AEStronglyMeasurable (B n) μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 0) ∧
      Tendsto (fun n => B n ω) atTop (𝓝 1))
    (hvar : ∀ n ω, 0 ≤ B n ω - (A n ω) ^ 2)
    (hA : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * A n ω)
      atTop U (fun _ => μ) μ₁)
    (hB : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (B n ω - 1))
      atTop V (fun _ => μ) μ₂) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      ((A n ω) ^ 2 + (Real.sqrt (B n ω - (A n ω) ^ 2) - 1) ^ 2)) atTop 0 := by
  let D : ℕ → Ω → ℝ := fun n ω => Real.sqrt (B n ω - (A n ω) ^ 2)
  let R : ℕ → Ω → ℝ := fun n ω => (D n ω - 1) / (D n ω + 1)
  have ha : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω h using h.1
  have hd : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 1) := by
    filter_upwards [hae] with ω h
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (h.2.sub (h.1.pow 2))
    simpa [D] using ht
  have hr : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
    filter_upwards [hd] with ω h
    have ht := (h.sub_const 1).div (h.add_const 1) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    simpa [R] using ht
  have har : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω * R n ω) atTop (𝓝 0) := by
    filter_upwards [ha, hr] with ω h₁ h₂
    simpa using h₁.mul h₂
  have hDm : ∀ n, AEMeasurable (D n) μ := by
    intro n
    exact Real.continuous_sqrt.measurable.comp_aemeasurable
      ((hmB n).aemeasurable.sub ((hmA n).aemeasurable.pow_const 2))
  have hRm : ∀ n, AEMeasurable (R n) μ := by
    intro n
    exact ((hDm n).sub_const 1).div ((hDm n).add_const 1)
  have hARm : ∀ n, AEMeasurable (fun ω => A n ω * R n ω) μ :=
    fun n => (hmA n).aemeasurable.mul (hRm n)
  have hAp : TendstoInMeasure μ A atTop 0 :=
    tendstoInMeasure_of_tendsto_ae hmA (by simpa using ha)
  have hRp : TendstoInMeasure μ R atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hRm n).aestronglyMeasurable) (by simpa using hr)
  have hARp : TendstoInMeasure μ (fun n ω => A n ω * R n ω) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hARm n).aestronglyMeasurable) (by simpa using har)
  let P₁ : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n * A n ω) * A n ω
  let P₂ : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n * (B n ω - 1)) * R n ω
  let P₃ : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n * A n ω) * (A n ω * R n ω)
  have hp₁ : TendstoInMeasure μ P₁ atTop 0 :=
    product_vanishes_of_distribution_and_probability μ μ₁ _ A U hA hAp
      (fun n => (hmA n).aemeasurable)
  have hp₂ : TendstoInMeasure μ P₂ atTop 0 :=
    product_vanishes_of_distribution_and_probability μ μ₂ _ R V hB hRp hRm
  have hp₃ : TendstoInMeasure μ P₃ atTop 0 :=
    product_vanishes_of_distribution_and_probability μ μ₁ _ _ U hA hARp hARm
  have hpm₁ : ∀ n, AEMeasurable (P₁ n) μ := fun n =>
    ((hmA n).aemeasurable.const_mul _).mul (hmA n).aemeasurable
  have hpm₂ : ∀ n, AEMeasurable (P₂ n) μ := fun n =>
    (((hmB n).aemeasurable.sub_const 1).const_mul _).mul (hRm n)
  have hpm₃ : ∀ n, AEMeasurable (P₃ n) μ := fun n =>
    ((hmA n).aemeasurable.const_mul _).mul (hARm n)
  have hsum := sum_vanishes_in_probability μ P₁ P₂ hp₁ hp₂ hpm₁ hpm₂
  have hneg := const_mul_vanishes_in_probability μ P₃ (-1) hp₃ hpm₃
  have hall := sum_vanishes_in_probability μ (fun n ω => P₁ n ω + P₂ n ω)
    (fun n ω => -1 * P₃ n ω) hsum hneg
    (fun n => (hpm₁ n).add (hpm₂ n)) (fun n => (hpm₃ n).const_mul (-1))
  apply TendstoInMeasure.congr_left _ hall
  intro n
  apply ae_of_all
  intro ω
  have h := scaled_remainder_decomposition (A n ω) (B n ω) (Real.sqrt n) (hvar n ω)
  dsimp only at h
  simpa [P₁, P₂, P₃, R, D, sub_eq_add_neg] using h.symm

/-- The paper's i.i.d. and fourth-moment assumptions imply that the
    empirical threshold's nonlinear remainder is negligible at root-n scale. -/
theorem sample_remainder_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      ((sampleAverage Z n ω) ^ 2 + (sampleSd Z n ω - 1) ^ 2)) atTop 0 := by
  let Q : ℕ → Ω → ℝ := fun i ω => Z i ω ^ 2
  have hm1 : MemLp (Z 0) 2 μ := (memLp_two_iff_integrable_sq h1.1).2 h2
  have hm2 : MemLp (Q 0) 2 μ := by
    apply (memLp_two_iff_integrable_sq h2.1).2
    simpa [Q, ← pow_mul] using h4
  have hi2 : iIndepFun Q μ := by
    exact hindep.comp (fun (_ : ℕ) (x : ℝ) => x ^ 2) (by intro i; fun_prop)
  have hid2 : ∀ i, IdentDistrib (Q i) (Q 0) μ μ := fun i =>
    (hident i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
  let μ₁ := gaussianReal 0 (Var[Z 0; μ]).toNNReal
  let μ₂ := gaussianReal 0 (Var[Q 0; μ]).toNNReal
  have hA0 := sample_average_central_limit μ μ₁ Z id hm1 hindep hident (HasLaw.id)
  have hA : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * sampleAverage Z n ω)
      atTop (id : ℝ → ℝ) (fun _ => μ) μ₁ := by simpa [m1] using hA0
  have hB0 := sample_average_central_limit μ μ₂ Q id hm2 hi2 hid2 (HasLaw.id)
  have hB : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (sampleSecond Z n ω - 1))
      atTop (id : ℝ → ℝ) (fun _ => μ) μ₂ := by simpa [Q, sampleSecond, sampleAverage, m2] using hB0
  have hmA : ∀ n, AEStronglyMeasurable (sampleAverage Z n) μ := by
    intro n
    exact ((Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _).aestronglyMeasurable
  have hmB : ∀ n, AEStronglyMeasurable (sampleSecond Z n) μ := by
    intro n
    exact ((Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst.pow_const 2)).div_const _).aestronglyMeasurable
  have hcons : ∀ᵐ ω ∂μ, Tendsto (fun n => sampleAverage Z n ω) atTop (𝓝 0) ∧
      Tendsto (fun n => sampleSecond Z n ω) atTop (𝓝 1) := by
    simpa [sampleAverage, sampleSecond] using sample_moments_consistent μ Z h1 h2 m1 m2 hindep hident
  have hvar : ∀ n ω, 0 ≤ sampleSecond Z n ω - (sampleAverage Z n ω) ^ 2 :=
    fun n ω => empirical_variance_nonnegative (fun i => Z i ω) n
  simpa [sampleSd] using standardized_remainder_vanishes μ μ₁ μ₂
    (sampleAverage Z) (sampleSecond Z) id id hmA hmB hcons hvar hA hB

/-- The scaled difference between the sample threshold and its influence
    average is exactly the scaled nonlinear remainder. -/
theorem sample_threshold_scaled_remainder {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (c : ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt n * (sampleThreshold Z c n ω - c) -
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, influence c (Z i ω) =
      -(c / 2) * (Real.sqrt n *
        ((sampleAverage Z n ω) ^ 2 + (sampleSd Z n ω - 1) ^ 2)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have he := empirical_threshold_expansion (fun i => Z i ω) n c hn
    dsimp only at he
    have hs := sqrt_mean_normalization n (∑ i ∈ Finset.range n, influence c (Z i ω)) 0
    simp only [mul_zero, sub_zero] at hs
    change Real.sqrt n *
      ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) + c *
        Real.sqrt ((∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ) -
          ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) ^ 2) - c) - _ = _
    rw [he, ← hs]
    simp only [sampleAverage, sampleSd, sampleSecond]
    ring

/-- The actual sample mean-plus-standard-deviation threshold satisfies the
    CLT, under i.i.d. standardized scores and the stated moment assumptions. -/
theorem sample_threshold_central_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c γ κ : ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (h3 : Integrable (fun ω => Z 0 ω ^ 3) μ) (h4 : Integrable (fun ω => Z 0 ω ^ 4) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (m3 : (∫ ω, Z 0 ω ^ 3 ∂μ) = γ) (m4 : (∫ ω, Z 0 ω ^ 4 ∂μ) = κ)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hY : HasLaw Y (gaussianReal 0 (1 + c * γ + c ^ 2 * (κ - 1) / 4).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (sampleThreshold Z c n ω - c))
      atTop Y (fun _ => μ) μ' := by
  let L : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, influence c (Z i ω)
  let T : ℕ → Ω → ℝ := fun n ω => Real.sqrt n * (sampleThreshold Z c n ω - c)
  let R : ℕ → Ω → ℝ := fun n ω => Real.sqrt n *
    ((sampleAverage Z n ω) ^ 2 + (sampleSd Z n ω - 1) ^ 2)
  have hL : TendstoInDistribution L atTop Y (fun _ => μ) μ' :=
    influence_central_limit_of_iid μ μ' Z Y c γ κ h1 h2 h3 h4 m1 m2 m3 m4 hindep hident hY
  have hR : TendstoInMeasure μ R atTop 0 := sample_remainder_vanishes μ Z h1 h2 h4 m1 m2 hindep hident
  have hRm : ∀ n, AEMeasurable (R n) μ := by
    intro n
    have ha : AEMeasurable (sampleAverage Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst)).div_const _
    have hb : AEMeasurable (sampleSecond Z n) μ :=
      (Finset.aemeasurable_fun_sum _ (fun i _ => (hident i).aemeasurable_fst.pow_const 2)).div_const _
    have hd : AEMeasurable (sampleSd Z n) μ :=
      Real.continuous_sqrt.measurable.comp_aemeasurable (hb.sub (ha.pow_const 2))
    exact ((ha.pow_const 2).add ((hd.sub_const 1).pow_const 2)).const_mul _
  have hneg := const_mul_vanishes_in_probability μ R (-(c / 2)) hR hRm
  have hdiff : TendstoInMeasure μ (T - L) atTop 0 := by
    apply TendstoInMeasure.congr_left _ hneg
    intro n
    exact ae_of_all _ (fun ω => (sample_threshold_scaled_remainder Z c n ω).symm)
  have hTm : ∀ n, AEMeasurable (T n) μ := by
    intro n
    exact ((sample_threshold_aemeasurable μ Z c (fun i => (hident i).aemeasurable_fst) n).sub_const c).const_mul _
  exact transfer_limit_of_negligible_remainder μ μ' L T Y hL hdiff hTm

/-- A one-dimensional delta method for almost surely consistent statistics.
    The explicit measurability hypothesis can be discharged for a particular
    score distribution. -/
theorem delta_method_of_ae_consistency {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (T : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (Y : Ω' → ℝ) (g : ℝ → ℝ) (x d : ℝ)
    (hg : HasDerivAt g d x)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 x))
    (hslope : ∀ n, AEStronglyMeasurable (fun ω => dslope g x (T n ω)) μ)
    (hlimit : TendstoInDistribution (fun n ω => scale n * (T n ω - x))
      atTop Y (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => scale n * (g (T n ω) - g x))
      atTop (fun ω => Y ω * d) (fun _ => μ) μ' := by
  have hslope_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n => dslope g x (T n ω)) atTop (𝓝 d) := by
    filter_upwards [hT] with ω hω
    have hc : ContinuousAt (dslope g x) x := continuousAt_dslope_same.mpr hg.differentiableAt
    have h := hc.tendsto.comp hω
    simpa [dslope_same, hg.deriv] using h
  have hslope_prob : TendstoInMeasure μ (fun n ω => dslope g x (T n ω)) atTop
      (fun _ => d) := tendstoInMeasure_of_tendsto_ae hslope hslope_ae
  have hm := hlimit.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) hslope_prob
    (fun n => (hslope n).aemeasurable)
  convert hm using 1
  funext n ω
  have hid : (T n ω - x) * dslope g x (T n ω) = g (T n ω) - g x := by
    simpa only [smul_eq_mul] using sub_smul_dslope g x (T n ω)
  rw [← hid]
  ring

/-- For a continuous score-to-risk function, the measurability condition in
    the delta method follows from measurability of the estimator itself. -/
theorem delta_method_of_continuous_risk {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (T : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (Y : Ω' → ℝ) (g : ℝ → ℝ) (x d : ℝ)
    (hg_cont : Continuous g) (hg : HasDerivAt g d x)
    (hT_meas : ∀ n, AEStronglyMeasurable (T n) μ)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 x))
    (hlimit : TendstoInDistribution (fun n ω => scale n * (T n ω - x))
      atTop Y (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => scale n * (g (T n ω) - g x))
      atTop (fun ω => Y ω * d) (fun _ => μ) μ' := by
  have hcont : Continuous (dslope g x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y = x
    · subst y
      exact continuousAt_dslope_same.mpr hg.differentiableAt
    · exact (continuousAt_dslope_of_ne hy).mpr hg_cont.continuousAt
  exact delta_method_of_ae_consistency μ μ' T scale Y g x d hg hT
    (fun n => hcont.comp_aestronglyMeasurable (hT_meas n)) hlimit

/-- Scaling the Gaussian limit by the derivative of the false-alarm rate
    gives the variance multiplier appearing in Proposition 1. -/
theorem false_alarm_gaussian_scaling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (v : NNReal) (φ : ℝ)
    (hY : HasLaw Y (gaussianReal 0 v) μ) :
    HasLaw (fun ω => Y ω * (-φ))
      (gaussianReal 0 (⟨φ ^ 2, sq_nonneg φ⟩ * v)) μ := by
  simpa using gaussianReal_mul_const hY (-φ)

/-- A continuous density gives the derivative of a distribution function
    whose increments are its integrals. -/
theorem cdf_has_derivative_of_continuous_density (F f : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f)
    (hincrements : ∀ y, F y = F c + ∫ u in c..y, f u) :
    HasDerivAt F (f c) c := by
  have hi : HasDerivAt (fun y => ∫ u in c..y, f u) (f c) c :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable c c)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h := (hasDerivAt_const c (F c)).add hi
  have heq : (fun y => F c + ∫ u in c..y, f u) = F := funext (fun y => (hincrements y).symm)
  change HasDerivAt (fun y => F c + ∫ u in c..y, f u) (0 + f c) c at h
  rw [heq] at h
  simpa using h

/-- A cumulative distribution represented by integrating a continuous,
    integrable density has that density as its derivative. -/
theorem integral_cdf_has_derivative (f : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f) (hint : Integrable f volume) :
    HasDerivAt (fun y => ∫ u in Set.Iic y, f u) (f c) c := by
  apply cdf_has_derivative_of_continuous_density _ f c hf
  intro y
  have h := intervalIntegral.integral_Iic_sub_Iic (a := c) (b := y)
    hint.integrableOn hint.integrableOn
  linarith

/-- The actual CDF of a probability measure with continuous nonnegative
    density has the density as its derivative. -/
theorem probability_cdf_has_derivative (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (c : ℝ) (hf : Continuous f) (hfi : Integrable f volume)
    (hpos : ∀ x, 0 ≤ f x)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    HasDerivAt (fun y => ProbabilityTheory.cdf ν y) (f c) c := by
  have heq : (fun y => ProbabilityTheory.cdf ν y) =
      (fun y => ∫ u in Set.Iic y, f u) := by
    funext y
    rw [ProbabilityTheory.cdf_eq_real, hν, measureReal_def,
      withDensity_apply _ measurableSet_Iic]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hpos) hf.aestronglyMeasurable).symm
  rw [heq]
  exact integral_cdf_has_derivative f c hf hfi

/-- A detector's false-alarm probability is one minus the CDF of its
    score distribution, with the paper's strict threshold convention. -/
theorem score_survival_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (τ : ℝ) :
    ν.real (Set.Ioi τ) = 1 - ProbabilityTheory.cdf ν τ := by
  rw [ProbabilityTheory.cdf_eq_real]
  have h := measureReal_add_measureReal_compl (μ := ν) (s := Set.Iic τ) measurableSet_Iic
  simp only [Set.compl_Iic, probReal_univ] at h
  linarith

/-- The false-alarm rate of a score function is the survival probability
    of the score's pushforward distribution. -/
theorem score_false_alarm_eq_survival {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (τ : ℝ) :
    μ.real {ω | τ < Z ω} = (μ.map Z).real (Set.Ioi τ) := by
  unfold Measure.real
  rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Ioi]
  rfl

/-- Given the threshold CLT, the false-alarm CLT follows for a continuous
    score distribution differentiable at the borrowed constant. -/
theorem false_alarm_limit_of_threshold_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c φ : ℝ) (F : ℝ → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hF : Continuous F) (hFderiv : HasDerivAt F φ c)
    (hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (sampleThreshold Z c n ω - c)) atTop Y (fun _ => μ) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * ((1 - F (sampleThreshold Z c n ω)) - (1 - F c)))
      atTop (fun ω => Y ω * (-φ)) (fun _ => μ) μ' := by
  have hT : ∀ᵐ ω ∂μ, Tendsto (fun n => sampleThreshold Z c n ω) atTop (𝓝 c) := by
    simpa [sampleThreshold] using sample_threshold_consistent μ Z c h1 h2 m1 m2 hindep hident
  have hm : ∀ n, AEStronglyMeasurable (sampleThreshold Z c n) μ := by
    intro n
    exact (sample_threshold_aemeasurable μ Z c (fun i => (hident i).aemeasurable_fst) n).aestronglyMeasurable
  have hd : HasDerivAt (fun x => 1 - F x) (-φ) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).sub hFderiv
  exact delta_method_of_continuous_risk μ μ' (sampleThreshold Z c)
    (fun (n : ℕ) => Real.sqrt n) Y (fun x => 1 - F x) c (-φ)
    (continuous_const.sub hF) hd hm hT hlimit

/-- Density-specialized false-alarm limit, still conditional on the
    central limit theorem for the empirical threshold itself. -/
theorem false_alarm_limit_of_continuous_density {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : ℕ → Ω → ℝ) (Y : Ω' → ℝ) (c : ℝ) (f : ℝ → ℝ)
    (h1 : Integrable (Z 0) μ) (h2 : Integrable (fun ω => Z 0 ω ^ 2) μ)
    (m1 : (∫ ω, Z 0 ω ∂μ) = 0) (m2 : (∫ ω, Z 0 ω ^ 2 ∂μ) = 1)
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hf : Continuous f) (hfi : Integrable f volume)
    (hlimit : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (sampleThreshold Z c n ω - c))
      atTop Y (fun _ => μ) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n *
        ((1 - ∫ u in Set.Iic (sampleThreshold Z c n ω), f u) -
          (1 - ∫ u in Set.Iic c, f u)))
      atTop (fun ω => Y ω * (-f c)) (fun _ => μ) μ' := by
  have hc : Continuous (fun y => ∫ u in Set.Iic y, f u) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (integral_cdf_has_derivative f y hf hfi).continuousAt
  exact false_alarm_limit_of_threshold_limit μ μ' Z Y c (f c)
    (fun y => ∫ u in Set.Iic y, f u) h1 h2 m1 m2 hindep hident hc
    (integral_cdf_has_derivative f c hf hfi) hlimit

/-- First assertion of Proposition 1 for standardized i.i.d. scores with a
    continuous integrable density. The limit variable is a scaled Gaussian;
    `false_alarm_gaussian_scaling` identifies its claimed variance. -/
theorem borrowed_false_alarm_central_limit {Ω Ω' : Type*}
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
        (μ.real {ω' | sampleThreshold Z c n ω < Z 0 ω'} - μ.real {ω' | c < Z 0 ω'}))
      atTop (fun ω => Y ω * (-f c)) (fun _ => μ) μ' := by
  let ν := μ.map (Z 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hident 0).aemeasurable_fst
  have hF : Continuous (fun y => ProbabilityTheory.cdf ν y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (probability_cdf_has_derivative ν f y hf hfi hpos hlaw).continuousAt
  have hd := probability_cdf_has_derivative ν f c hf hfi hpos hlaw
  have hT := sample_threshold_central_limit μ μ' Z Y c γ κ h1 h2 h3 h4
    m1 m2 m3 m4 hindep hident hY
  have hlim := false_alarm_limit_of_threshold_limit μ μ' Z Y c (f c)
    (fun y => ProbabilityTheory.cdf ν y) h1 h2 m1 m2 hindep hident hF hd hT
  convert hlim using 1
  funext n ω
  have hsurv (τ : ℝ) : μ.real {ω' | τ < Z 0 ω'} = 1 - ProbabilityTheory.cdf ν τ := by
    rw [score_false_alarm_eq_survival μ (Z 0) (hident 0).aemeasurable_fst τ]
    exact score_survival_eq_one_sub_cdf ν τ
  rw [hsurv, hsurv]

#print axioms influence_mean_zero
#print axioms influence_memLp_of_moments
#print axioms threshold_linearization_identity
#print axioms scaled_remainder_decomposition
#print axioms empirical_influence_identity
#print axioms empirical_variance_nonnegative
#print axioms empirical_threshold_expansion
#print axioms sqrt_mean_normalization
#print axioms sample_average_central_limit
#print axioms sample_moments_consistent
#print axioms sample_threshold_consistent
#print axioms sample_threshold_aemeasurable
#print axioms influence_variance
#print axioms influence_central_limit
#print axioms influence_central_limit_of_iid
#print axioms transfer_limit_of_negligible_remainder
#print axioms inMeasure_zero_of_inDistribution_zero
#print axioms product_vanishes_of_distribution_and_probability
#print axioms sum_vanishes_in_probability
#print axioms const_mul_vanishes_in_probability
#print axioms standardized_remainder_vanishes
#print axioms sample_remainder_vanishes
#print axioms sample_threshold_scaled_remainder
#print axioms sample_threshold_central_limit
#print axioms delta_method_of_ae_consistency
#print axioms delta_method_of_continuous_risk
#print axioms false_alarm_gaussian_scaling
#print axioms cdf_has_derivative_of_continuous_density
#print axioms integral_cdf_has_derivative
#print axioms probability_cdf_has_derivative
#print axioms score_survival_eq_one_sub_cdf
#print axioms score_false_alarm_eq_survival
#print axioms false_alarm_limit_of_threshold_limit
#print axioms false_alarm_limit_of_continuous_density
#print axioms borrowed_false_alarm_central_limit
end TailTransfer
