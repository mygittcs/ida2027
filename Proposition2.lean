import TailTransfer
import OrderStatistic

/-! Concrete leave-one-out thresholds for the conservative transfer result. -/
namespace TailTransfer

noncomputable def looOrderStatistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι - 1) (v : ι → ℝ) (i : ι) : ℝ :=
  kthValue v (Finset.univ.erase i) k (by simpa using hk)

/-- The concrete leave-one-out order statistic satisfies the rank condition. -/
theorem looOrderStatistic_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι - 1) (hkpos : 0 < k)
    (v : ι → ℝ) (i : ι) :
    k ≤ ((Finset.univ.erase i).filter (fun j => v j ≤ looOrderStatistic k hk v i)).card := by
  exact kthValue_rank v (Finset.univ.erase i) k (by simpa using hk) hkpos

/-- The concrete threshold is equivariant under swapping the held-out task. -/
theorem looOrderStatistic_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι - 1) (hkpos : 0 < k)
    (v : ι → ℝ) (i target : ι) :
    looOrderStatistic k hk (fun j => v ((Equiv.swap i target) j)) i =
      looOrderStatistic k hk v target := by
  classical
  have hmap : (Finset.univ.erase i).map (Equiv.swap i target).toEmbedding =
      Finset.univ.erase target := by
    rw [Finset.map_erase, Finset.map_univ_equiv]
    simp
  have h := kthValue_map (Equiv.swap i target) v (Finset.univ.erase i) k (by simpa using hk) hkpos
  simpa [looOrderStatistic, hmap] using h

/-- The concrete threshold is measurable in the vector of required constants. -/
theorem measurable_looOrderStatistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : k ≤ Fintype.card ι - 1) (i : ι) :
    Measurable (fun v : ι → ℝ => looOrderStatistic k hk v i) := by
  exact measurable_kthValue (Finset.univ.erase i) k (by simpa using hk)

/-- Raising a threshold cannot increase the normal false-alarm probability. -/
noncomputable def alarmRate {U : Type*} [MeasurableSpace U]
    (μ : MeasureTheory.Measure U) (score : U → ℝ) (threshold : ℝ) : ℝ :=
  μ.real {u | threshold < score u}

theorem alarmRate_antitone {U : Type*} [MeasurableSpace U]
    (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
    (score : U → ℝ) : Antitone (alarmRate μ score) := by
  intro a b hab
  apply MeasureTheory.measureReal_mono
  · intro u hu
    change b < score u at hu
    change a < score u
    exact lt_of_le_of_lt hab hu
  · exact MeasureTheory.measure_ne_top μ _

/-- Raising the borrowed constant cannot increase the chance that the
    false-alarm rate exceeds the operational tolerance. -/
noncomputable def operationalRisk {U F : Type*} [MeasurableSpace U] [MeasurableSpace F]
    (μ : MeasureTheory.Measure U) (ν : MeasureTheory.Measure F)
    (score : F → U → ℝ) (mean sd : F → ℝ) (α : ℝ) (c : ℝ) : ℝ :=
  ν.real {f | α < alarmRate μ (score f) (mean f + c * sd f)}

theorem operationalRisk_antitone {U F : Type*} [MeasurableSpace U] [MeasurableSpace F]
    (μ : MeasureTheory.Measure U) (ν : MeasureTheory.Measure F)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (score : F → U → ℝ) (mean sd : F → ℝ) (α : ℝ) (hsd : ∀ f, 0 ≤ sd f) :
    Antitone (operationalRisk μ ν score mean sd α) := by
  intro a b hab
  apply MeasureTheory.measureReal_mono
  · intro f hf
    change α < alarmRate μ (score f) (mean f + b * sd f) at hf
    change α < alarmRate μ (score f) (mean f + a * sd f)
    have hle : mean f + a * sd f ≤ mean f + b * sd f := by nlinarith [hsd f]
    exact lt_of_lt_of_le hf (alarmRate_antitone μ (score f) hle)
  · exact MeasureTheory.measure_ne_top ν _

/-- Task-level guarantee for concrete leave-one-out order statistics. The
    required constants are finite, measurable and attain their risk target;
    the operational risk is an antitone measurable function of the threshold.
    These assumptions spell out the paper's implicit existence and
    measurability requirements. -/
theorem concrete_conservative_transfer {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (required : Ω → ι → ℝ) (risk : Ω → ι → ℝ → ℝ)
    (β δ : ℝ) (target : ι)
    (hN : 0 < Fintype.card ι)
    (hk : ⌈(1-δ) * Fintype.card ι⌉₊ ≤ Fintype.card ι - 1)
    (hkpos : 0 < ⌈(1-δ) * Fintype.card ι⌉₊)
    (hrequired_meas : Measurable required)
    (hexch : ∀ i, ProbabilityTheory.IdentDistrib required
      (fun ω j => required ω ((Equiv.swap i target) j)) μ μ)
    (hmono : ∀ ω i, Antitone (risk ω i))
    (hrequired : ∀ ω i, risk ω i (required ω i) ≤ β)
    (hrisk : MeasurableSet {ω | β < risk ω target
      (looOrderStatistic ⌈(1-δ) * Fintype.card ι⌉₊ hk (required ω) target)}) :
    1 - δ ≤ μ.real {ω | risk ω target
      (looOrderStatistic ⌈(1-δ) * Fintype.card ι⌉₊ hk (required ω) target) ≤ β} := by
  let k := ⌈(1-δ) * Fintype.card ι⌉₊
  let τ := looOrderStatistic k hk
  let R : Ω → ι → ℝ := fun ω i => risk ω i (τ (required ω) i)
  have hset : ∀ i, MeasurableSet {v : ι → ℝ | τ v i < v i} := by
    intro i
    exact measurableSet_lt (measurable_looOrderStatistic k hk i) (measurable_pi_apply i)
  have hmeas : ∀ i, MeasurableSet {ω | τ (required ω) i < required ω i} := by
    intro i
    exact (hset i).preimage hrequired_meas
  have hequiv : ∀ (v : ι → ℝ) i,
      τ (fun j => v ((Equiv.swap i target) j)) i = τ v target := by
    intro v i
    exact looOrderStatistic_swap k hk hkpos v i target
  have horder : ∀ ω i, k ≤ ((Finset.univ.erase i).filter
      (fun j => required ω j ≤ τ (required ω) i)).card := by
    intro ω i
    exact looOrderStatistic_rank k hk hkpos (required ω) i
  have hgood : ∀ ω i, required ω i ≤ τ (required ω) i → R ω i ≤ β := by
    intro ω i hle
    exact controlled_risk_of_antitone (fun i => risk ω i) (required ω) β
      (hmono ω) (hrequired ω) i (τ (required ω) i) hle
  have hkN : k ≤ Fintype.card ι := by omega
  exact exchangeable_abstract_success μ required τ R β δ target hN hkN hexch hequiv hset hmeas horder hgood hrisk

/-- Proposition 2 instantiated with normal-input and fit/calibration measures.
    Required constants attain the defining risk condition, all relevant
    quantities are measurable, and each required constant is finite. -/
theorem paper_proposition2 {Ω ι U F : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [MeasurableSpace U] [MeasurableSpace F]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (normal : Ω → ι → MeasureTheory.Measure U)
    (fitCal : Ω → ι → MeasureTheory.Measure F)
    (hNormal : ∀ ω i, MeasureTheory.IsProbabilityMeasure (normal ω i))
    (hFitCal : ∀ ω i, MeasureTheory.IsProbabilityMeasure (fitCal ω i))
    (score : Ω → ι → F → U → ℝ) (mean sd : Ω → ι → F → ℝ)
    (hsd : ∀ ω i f, 0 ≤ sd ω i f)
    (α β δ : ℝ) (required : Ω → ι → ℝ) (target : ι)
    (hN : 0 < Fintype.card ι)
    (hk : ⌈(1-δ) * Fintype.card ι⌉₊ ≤ Fintype.card ι - 1)
    (hkpos : 0 < ⌈(1-δ) * Fintype.card ι⌉₊)
    (hrequired_meas : Measurable required)
    (hexch : ∀ i, ProbabilityTheory.IdentDistrib required
      (fun ω j => required ω ((Equiv.swap i target) j)) P P)
    (hrequired : ∀ ω i, operationalRisk (normal ω i) (fitCal ω i)
      (score ω i) (mean ω i) (sd ω i) α (required ω i) ≤ β)
    (hrisk : MeasurableSet {ω | β < operationalRisk (normal ω target) (fitCal ω target)
      (score ω target) (mean ω target) (sd ω target) α
      (looOrderStatistic ⌈(1-δ) * Fintype.card ι⌉₊ hk (required ω) target)}) :
    1 - δ ≤ P.real {ω | operationalRisk (normal ω target) (fitCal ω target)
      (score ω target) (mean ω target) (sd ω target) α
      (looOrderStatistic ⌈(1-δ) * Fintype.card ι⌉₊ hk (required ω) target) ≤ β} := by
  apply concrete_conservative_transfer P required
    (fun ω i c => operationalRisk (normal ω i) (fitCal ω i) (score ω i) (mean ω i) (sd ω i) α c)
    β δ target hN hk hkpos hrequired_meas hexch
  · intro ω i
    letI := hNormal ω i
    letI := hFitCal ω i
    exact operationalRisk_antitone (normal ω i) (fitCal ω i)
      (score ω i) (mean ω i) (sd ω i) α (hsd ω i)
  · exact hrequired
  · exact hrisk

#print axioms looOrderStatistic_rank
#print axioms looOrderStatistic_swap
#print axioms measurable_looOrderStatistic
#print axioms alarmRate_antitone
#print axioms operationalRisk_antitone
#print axioms concrete_conservative_transfer
#print axioms paper_proposition2
end TailTransfer
