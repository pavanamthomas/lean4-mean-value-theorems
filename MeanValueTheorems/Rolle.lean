/-
Copyright (c) 2026 The MeanValueTheorems contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Rolle's theorem

A continuous real function on `[a, b]` with equal endpoint values has
an interior local extremum. If it is also differentiable on `(a, b)`,
the derivative vanishes at that point.

mathlib already proves this as `exists_hasDerivAt_eq_zero`. This file
reconstructs the classical argument from the extreme value theorem and
Fermat's interior-extremum lemma, so the dependence is explicit.
-/

namespace MeanValueTheorems

open Set Filter Topology

variable {f f' : ℝ → ℝ} {a b : ℝ}

/-- Midpoint of a nonempty open interval. -/
lemma mem_Ioo_midpoint (hab : a < b) : (a + b) / 2 ∈ Ioo a b := by
  constructor
  · have : (0 : ℝ) < 2 := two_pos
    rw [lt_div_iff₀ this, mul_two]
    linarith
  · have : (0 : ℝ) < 2 := two_pos
    rw [div_lt_iff₀ this, mul_two]
    linarith

/-!
MATHEMATICAL INTENT: a continuous real function on `[a, b]` with
`f(a) = f(b)` attains a local extremum at some point of `(a, b)`.
LEAN REPRESENTATION: `∃ c ∈ Ioo a b, IsLocalExtr f c`.
ASSUMPTIONS: `a < b`, `ContinuousOn f (Icc a b)`, and `f a = f b`.
Without `a < b` the open interval is empty. Continuity on the open
interval alone does not give compactness, so extrema need not exist.
PROOF ARCHITECTURE: EVT supplies a global min and max on the compact
interval. If both are equal to the common endpoint value, `f` is
constant and the midpoint is a local minimum. Otherwise the strict
extremum cannot occur at an endpoint, so it lies in `(a, b)` and is
local because `[a, b]` is a neighbourhood of every interior point.
KEY MATHLIB API: `IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn`,
`IsMinOn.isLocalMin`, `IsMaxOn.isLocalMax`, `Icc_mem_nhds`
-/
theorem exists_isLocalExtr_of_eq_ends (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfI : f a = f b) : ∃ c ∈ Ioo a b, IsLocalExtr f c := by
  obtain ⟨c, cmem, hcmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hfc
  obtain ⟨C, Cmem, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hfc
  by_cases hmin : f c = f a
  · by_cases hmax : f C = f a
    · have hconst : ∀ x ∈ Icc a b, f x = f a := fun x hx =>
        le_antisymm (hmax ▸ hcmax hx) (hmin ▸ hcmin hx)
      have hmid : (a + b) / 2 ∈ Ioo a b := mem_Ioo_midpoint hab
      refine ⟨(a + b) / 2, hmid, Or.inl ?_⟩
      have hmin' : IsMinOn f (Icc a b) ((a + b) / 2) := by
        intro x hx
        simp [hconst x hx, hconst _ (Ioo_subset_Icc_self hmid)]
      exact hmin'.isLocalMin (Icc_mem_nhds hmid.1 hmid.2)
    · have hCne_a : C ≠ a := fun h => hmax (by rw [h])
      have hCne_b : C ≠ b := fun h => hmax (by rw [h, hfI])
      have hCint : C ∈ Ioo a b :=
        ⟨lt_of_le_of_ne Cmem.1 hCne_a.symm, lt_of_le_of_ne Cmem.2 hCne_b⟩
      exact ⟨C, hCint, Or.inr (hcmax.isLocalMax (Icc_mem_nhds hCint.1 hCint.2))⟩
  · have hcne_a : c ≠ a := fun h => hmin (by rw [h])
    have hcne_b : c ≠ b := fun h => hmin (by rw [h, hfI])
    have hcint : c ∈ Ioo a b :=
      ⟨lt_of_le_of_ne cmem.1 hcne_a.symm, lt_of_le_of_ne cmem.2 hcne_b⟩
    exact ⟨c, hcint, Or.inl (hcmin.isLocalMin (Icc_mem_nhds hcint.1 hcint.2))⟩

/-!
MATHEMATICAL INTENT: if `f` is continuous on `[a, b]`, differentiable
on `(a, b)`, and `f(a) = f(b)`, then `f'(c) = 0` for some `c ∈ (a, b)`.
LEAN REPRESENTATION: `HasDerivAt` names the derivative; the conclusion
is `∃ c ∈ Ioo a b, f' c = 0`.
ASSUMPTIONS: `a < b`, continuity on the closed interval, a named
derivative at every interior point, and equal endpoint values.
Differentiability at the endpoints is not required.
PROOF ARCHITECTURE: the previous theorem supplies an interior local
extremum; Fermat's theorem (`IsLocalExtr.hasDerivAt_eq_zero`) forces
the derivative to vanish there.
KEY MATHLIB API: `IsLocalExtr.hasDerivAt_eq_zero`
COMMON FAILURE MODE: omitting `f a = f b`, or writing the conclusion
as `deriv f c = 0` without a differentiability hypothesis (`deriv`
returns `0` at non-differentiable points by definition).
-/
theorem rolle (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hfI : f a = f b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) : ∃ c ∈ Ioo a b, f' c = 0 := by
  obtain ⟨c, hc, hextr⟩ := exists_isLocalExtr_of_eq_ends hab hfc hfI
  exact ⟨c, hc, hextr.hasDerivAt_eq_zero (hff' c hc)⟩

/-- Affine correction used to reduce Lagrange's theorem to Rolle. -/
lemma hasDerivAt_const_mul_sub (k c x : ℝ) :
    HasDerivAt (fun t : ℝ => k * (t - c)) k x := by
  simpa using ((hasDerivAt_id' x).sub (hasDerivAt_const x c)).const_mul k

end MeanValueTheorems
