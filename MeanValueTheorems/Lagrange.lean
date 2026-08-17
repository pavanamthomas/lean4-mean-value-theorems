/-
Copyright (c) 2026 The MeanValueTheorems contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MeanValueTheorems.Rolle

/-!
# Lagrange's mean value theorem

If `f` is continuous on `[a, b]` and differentiable on `(a, b)`, then
the derivative attains the secant slope `(f(b) - f(a)) / (b - a)`.

mathlib already proves this as `exists_hasDerivAt_eq_slope`. This file
reduces the statement to Rolle by subtracting an affine correction.
-/

namespace MeanValueTheorems

open Set

variable {f f' : ℝ → ℝ} {a b : ℝ}

/-!
MATHEMATICAL INTENT: if `f` is continuous on `[a, b]` and differentiable
on `(a, b)`, then for some `c ∈ (a, b)` the derivative equals the
secant slope `(f(b) - f(a)) / (b - a)`.
LEAN REPRESENTATION: `∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a)`.
ASSUMPTIONS: `a < b`, `ContinuousOn f (Icc a b)`, and a named
derivative on `(a, b)`. Equal endpoint values are not assumed; they
are the special case that recovers Rolle.
PROOF ARCHITECTURE: apply Rolle to
`x ↦ f x - ((f b - f a) / (b - a)) * (x - a)`. The correction term is
chosen so that the new function has equal values at `a` and `b`. Its
derivative is `f' -` the secant slope, so a vanishing derivative is
the mean value identity.
KEY MATHLIB API: `HasDerivAt.sub`, `HasDerivAt.const_mul`,
`hasDerivAt_id'`, `hasDerivAt_const`, `div_mul_cancel₀`
COMMON FAILURE MODE: dividing by `b - a` without `a < b`, or
differentiating the correction as if it were constant.
-/
theorem lagrange_mean_value (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) := by
  set k := (f b - f a) / (b - a)
  let F : ℝ → ℝ := fun x => f x - k * (x - a)
  have hFcont : ContinuousOn F (Icc a b) :=
    hfc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hFends : F a = F b := by
    have hk : k * (b - a) = f b - f a :=
      div_mul_cancel₀ (f b - f a) (sub_ne_zero.2 hab.ne')
    calc
      F a = f a - k * (a - a) := rfl
      _ = f a := by simp
      _ = f b - (f b - f a) := by ring
      _ = f b - k * (b - a) := by rw [hk]
      _ = F b := rfl
  have hFderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f' x - k) x := fun x hx =>
    (hff' x hx).sub (hasDerivAt_const_mul_sub k a x)
  obtain ⟨c, hc, hc0⟩ := rolle hab hFcont hFends hFderiv
  exact ⟨c, hc, sub_eq_zero.mp hc0⟩

/-!
MATHEMATICAL INTENT: on `[a, b]` the mean value theorem for `x^2`
produces a point `c` with `2c = (b^2 - a^2) / (b - a)`.
LEAN REPRESENTATION: specialize `lagrange_mean_value` to `hasDerivAt_pow`.
ASSUMPTIONS: `a < b`.
PROOF ARCHITECTURE: continuity of `x ↦ x^2` and the derivative `2x`.
KEY MATHLIB API: `continuous_pow`, `hasDerivAt_pow`
-/
theorem mean_value_sq (hab : a < b) :
    ∃ c ∈ Ioo a b, 2 * c = (b ^ 2 - a ^ 2) / (b - a) := by
  have hcont : ContinuousOn (fun y : ℝ => y ^ 2) (Icc a b) :=
    (continuous_pow 2).continuousOn
  have hdiff : ∀ x ∈ Ioo a b, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x _ => by
    refine (hasDerivAt_pow (𝕜 := ℝ) 2 x).congr_deriv ?_
    simp [pow_one]
  exact lagrange_mean_value hab hcont hdiff

end MeanValueTheorems
