# lean4-mean-value-theorems

Rolle, Lagrange, and Cauchy, reconstructed from the extreme value theorem and Fermat's interior-extremum lemma rather than restated as mathlib one-liners.

mathlib already has `exists_hasDerivAt_eq_zero`, `exists_hasDerivAt_eq_slope`, and `exists_ratio_hasDerivAt_eq_ratio_slope`. The point of this repository is the classical argument:

1. a continuous function on `[a, b]` with equal endpoint values has an interior local extremum (EVT plus a neighbourhood argument);
2. at an interior local extremum the derivative vanishes (Fermat);
3. an affine correction reduces Lagrange to Rolle;
4. a bilinear combination reduces Cauchy to Rolle.

The proofs are compiled. No `sorry`, `admit`, or custom axioms.

Step 1 is written out in `exists_isLocalExtr_of_eq_ends`. Step 2 uses mathlib's `IsLocalExtr.hasDerivAt_eq_zero`; Fermat's lemma itself is not reconstructed here.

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
so the argument does not require `g' c ≠ 0`. The quotient form
`f' c / g' c = (f b - f a) / (g b - g a)` is not recorded as a separate theorem.

## Toolchain

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.0` (`lean-toolchain`) |
| mathlib tag | `v4.33.0` (`lakefile.toml`) |
| mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` (`lake-manifest.json`) |

## Layout

```
MeanValueTheorems.lean              root import
MeanValueTheorems/
  Rolle.lean                        interior extremum and Rolle
  Lagrange.lean                     Lagrange MVT and x² specialization
  Cauchy.lean                       Cauchy MVT
scripts/                            local build and placeholder checks
.github/workflows/ci.yml
```

## Build

Requires `elan` ([Lean installation](https://lean-lang.org/install/)).

```bash
lake exe cache get
lake build
```

Without the cache, `lake build` compiles mathlib from source. Helper: `bash scripts/build_and_check.sh`.
