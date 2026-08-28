# Roadmap

Fermat's interior-extremum lemma is taken from mathlib (`IsLocalExtr.hasDerivAt_eq_zero`). Reconstructing it from first principles would be a separate file, not a silent replacement of the import.

The quotient form of Cauchy's theorem (`f' c / g' c = …` with `g' c ≠ 0`) is not recorded. The product form in `Cauchy.lean` is deliberate so the proof does not branch on nonzero derivative. A quotient corollary would be a one-line `field` step after an explicit hypothesis.

Higher-dimensional mean value theorems and Taylor remain out of scope. This repository is the one-dimensional classical chain only.
