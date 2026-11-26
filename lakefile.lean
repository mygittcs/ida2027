import Lake
open Lake DSL

package «tail-transfer»
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.0"
lean_lib TailTransfer
lean_lib OrderStatistic
@[default_target]
lean_lib Proposition1
@[default_target]
lean_lib SampleVariance
@[default_target]
lean_lib Proposition2
@[default_target]
lean_lib Proposition1Quantile

@[default_target]
lean_lib PaperProposition1
