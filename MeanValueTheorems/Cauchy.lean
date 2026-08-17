/-
Copyright (c) 2026 The MeanValueTheorems contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MeanValueTheorems.Rolle

/-!
# Cauchy's mean value theorem

If `f` and `g` are continuous on `[a, b]` and differentiable on
`(a, b)`, then for some interior point the derivatives and net changes
satisfy `f'(c) (g(b) - g(a)) = g'(c) (f(b) - f(a))`.

The product form does not require `g' c ≠ 0`. mathlib already proves
this as `exists_ratio_hasDerivAt_eq_ratio_slope`. This file reduces
the statement to Rolle on `x ↦ f x * Δg - g x * Δf`.
-/

namespace MeanValueTheorems

open Set

variable {f f' g g' : ℝ → ℝ} {a b : ℝ}

/-!
MATHEMATICAL INTENT: if `f` and `g` are continuous on `[a, b]` and
differentiable on `(a, b)`, then for some `c ∈ (a, b)`
`f'(c) (g(b) - g(a)) = g'(c) (f(b) - f(a))`.
LEAN REPRESENTATION: the product form, which does not require
`g' c ≠ 0`.
ASSUMPTIONS: `a < b` and the same continuity / interior
differentiability hypotheses on both maps. The identity form
`f'(c) / g'(c) = (f(b) - f(a)) / (g(b) - g(a))` needs an extra
`g' c ≠ 0` that this statement avoids.
PROOF ARCHITECTURE: apply Rolle to
`x ↦ f x * (g b - g a) - g x * (f b - f a)`.
KEY MATHLIB API: `HasDerivAt.mul_const`, `HasDerivAt.sub`
COMMON FAILURE MODE: writing the quotient form without a nonzero
denominator, or applying Lagrange separately to `f` and `g` and
dividing the two identities (that argument also needs `g' c ≠ 0` at
the *same* point `c`).
-/
theorem cauchy_mean_value (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hgc : ContinuousOn g (Icc a b)) (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioo a b, f' c * (g b - g a) = g' c * (f b - f a) := by
  let F : ℝ → ℝ := fun x => f x * (g b - g a) - g x * (f b - f a)
  have hFcont : ContinuousOn F (Icc a b) :=
    (hfc.mul continuousOn_const).sub (hgc.mul continuousOn_const)
  have hFends : F a = F b := by
    dsimp [F]
    ring
  have hFderiv :
      ∀ x ∈ Ioo a b, HasDerivAt F (f' x * (g b - g a) - g' x * (f b - f a)) x :=
    fun x hx => ((hff' x hx).mul_const (g b - g a)).sub ((hgg' x hx).mul_const (f b - f a))
  obtain ⟨c, hc, hc0⟩ := rolle hab hFcont hFends hFderiv
  exact ⟨c, hc, sub_eq_zero.mp hc0⟩

end MeanValueTheorems
