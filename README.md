# lean4-mean-value-theorems

A Lean 4 + mathlib reconstruction of three named calculus theorems:
Rolle's theorem, Lagrange's mean value theorem, and Cauchy's mean
value theorem.

The proofs are compiled. The repository does not use `sorry`, `admit`,
or custom axioms.

## Purpose

mathlib already contains these results
(`exists_hasDerivAt_eq_zero`, `exists_hasDerivAt_eq_slope`,
`exists_ratio_hasDerivAt_eq_ratio_slope`). This project does not
restate them as one-liners. It records the classical argument:

1. a continuous function on `[a, b]` with equal endpoint values has an
   interior local extremum (extreme value theorem plus a neighbourhood
   argument);
2. at an interior local extremum the derivative vanishes (Fermat);
3. an affine correction reduces Lagrange's theorem to Rolle;
4. a bilinear combination reduces Cauchy's theorem to Rolle.

The reconstruction is the point of the repository.

## Theorems

| Theorem | Lean name | File |
| --- | --- | --- |
| Interior extremum when `f a = f b` | `exists_isLocalExtr_of_eq_ends` | `MeanValueTheorems/Rolle.lean` |
| Rolle | `rolle` | `MeanValueTheorems/Rolle.lean` |
| Lagrange mean value theorem | `lagrange_mean_value` | `MeanValueTheorems/Lagrange.lean` |
| Cauchy mean value theorem | `cauchy_mean_value` | `MeanValueTheorems/Cauchy.lean` |
| Specialization to `x ↦ x²` | `mean_value_sq` | `MeanValueTheorems/Lagrange.lean` |

Cauchy is stated in product form
`f' c * (g b - g a) = g' c * (f b - f a)`,
so the argument does not require `g' c ≠ 0`.

## Environment

Pinned in this repository, matching the rest of the Lean 4 portfolio:

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.0` (`lean-toolchain`) |
| mathlib tag | `v4.33.0` (`lakefile.toml`) |
| mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` (`lake-manifest.json`) |

## Repository architecture

```
MeanValueTheorems.lean              root import
MeanValueTheorems/
  Rolle.lean                        interior extremum and Rolle
  Lagrange.lean                     Lagrange MVT and x² specialization
  Cauchy.lean                       Cauchy MVT
scripts/                            local build and placeholder checks
.github/workflows/ci.yml            GitHub Actions
```

## How to build

Requires `elan` ([Lean installation](https://lean-lang.org/install/)).

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads precompiled mathlib oleans. Without it,
`lake build` will compile mathlib from source.

```bash
bash scripts/build_and_check.sh
```

## Related repositories

This is a named-theorem development. The other Lean 4 + mathlib
projects in the same portfolio are case libraries and review corpora,
not a substitute for this argument:

- [lean4-analysis-formalization](https://github.com/pavanamthomas/lean4-analysis-formalization)
- [lean4-ai-formalization-review](https://github.com/pavanamthomas/lean4-ai-formalization-review)
- [lean4-formalization-faithfulness](https://github.com/pavanamthomas/lean4-formalization-faithfulness)
- [lean4-proof-engineering](https://github.com/pavanamthomas/lean4-proof-engineering)
- [lean4-automation-debugging](https://github.com/pavanamthomas/lean4-automation-debugging)
- [lean4-optimization-economics](https://github.com/pavanamthomas/lean4-optimization-economics)
