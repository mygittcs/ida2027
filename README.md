# Building the Lean proofs

Install [Elan](https://github.com/leanprover/elan) to manage Lean. Then, from this directory, run:

```sh
lake update
lake exe cache get
lake build PaperProposition1 Proposition2
```

The `lean-toolchain` file selects Lean 4.29.0, and the project uses Mathlib 4.29.0. `PaperProposition1` checks Proposition 1; `Proposition2` checks Proposition 2.
