# Lean formalization status

The files use Lean and Mathlib 4.29.0. In this directory, run `lake update`, `lake exe cache get`, and `lake build`. The verification in this workspace used the pre-existing Mathlib 4.29.0 checkout at `~/Documents/ColdStorage/lean2weeks`. The proofs do not use `sorry` or user-defined axioms; `#print axioms` reports only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

## Proposition 2: verified under the stated conditions

`Proposition2.lean`, theorem `paper_proposition2`, proves the conservative transfer statement with general probability spaces and the paper's actual mean-plus-standard-deviation threshold and false-alarm risk. It uses the leave-one-out order statistic implemented in `OrderStatistic.lean` and allows ties. The required constants must be finite and attainable; the stated risk events and task vector must be measurable; the vector must be exchangeable; and the chosen rank must lie between 1 and K. The paper states these conditions and marks Proposition 2 with a check.

## Proposition 1: checked in original score units

`PaperProposition1.lean`, theorem `paper_proposition1_original_units`, combines both false-alarm limits in a single Lean statement. It explicitly uses original scores `a + σ Z` with `σ > 0`, the n−1 sample standard deviation and the sample-size index n. It assumes measurable i.i.d. scores, standardized moments through order four, a continuous integrable nonnegative density representing their law, and an interior target rate. The limiting variables are specified by their Gaussian laws, including their variances.

For the linearly interpolated percentile, `linearPercentileNormalizedError` uses the ordinary floor-based neighboring ranks and fractional interpolation weight from `Proposition1Quantile.lean`. The lower rank is clipped for finitely many initial sample sizes; `interpolation_lower_rank_eventually_formula` proves agreement with the usual linear percentile thereafter. Both normalized errors are set to zero at sample sizes below two, which has no effect on their limits. Lean checks the real-unit correspondence (`affine_borrowed_false_alarm_eq` and `cdf_affine_score`) and removal of the n+2 shift (`distribution_limit_restore_sample_size`).

The percentile result uses the root-n interpolation-gap proof in `interpolation_neighboring_cdf_gap_vanishes`. All named results compile without `sorry` or custom axioms; `#print axioms` reports Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. `PROPOSITION1_PROOF.md` is a conventional mathematical explanation of the proof.

`TailTransfer.lean` contains additional intermediate results; their presence does not by itself establish a full proposition.
