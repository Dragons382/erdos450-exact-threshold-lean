/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 450

*Reference:* [erdosproblems.com/450](https://www.erdosproblems.com/450)
-/

@[expose] public section

namespace Erdos450

/-- `m` has a divisor strictly between `n` and `2n`. -/
def HasMediumDivisor (n m : ℕ) : Prop := ∃ d : ℕ, n < d ∧ d < 2 * n ∧ d ∣ m

open scoped Classical in
/-- The number of integers strictly between `x` and `x + y` with a divisor in
`(n, 2n)`. -/
noncomputable def localCount (n x y : ℕ) : ℕ :=
  ((Finset.Ioo x (x + y)).filter (HasMediumDivisor n)).card

/-- Every window `(x, x+y)` has at most `ε y` integers with a divisor in `(n, 2n)`. -/
def UniformlySparse (ε : ℝ) (n y : ℕ) : Prop := ∀ x : ℕ, (localCount n x y : ℝ) ≤ ε * (y : ℝ)

/-- `Y ε n` is a sufficient window length: for every `ε > 0`, all large `n`, and
every `y ≥ Y ε n`, the window is `ε`-sparse. -/
def IsSufficientScale (Y : ℝ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ y : ℕ, Y ε n ≤ y → UniformlySparse ε n y

/-- The least window length `y₀` such that every window `(x, x+y)` with `y ≥ y₀` is
`ε`-sparse, or `⊤` if no such `y₀` exists. -/
noncomputable def windowThreshold (ε : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ y : {y : ℕ // ∀ z ≥ y, UniformlySparse ε n z}, (y.1 : ℕ∞)

/--
The answer is supplied by an explicit finite periodic
formula. With P = (2*n)!, C the count in one period,
and B(i,r) the count in the next r positions, a bad
positive length q*P+r+1 satisfies

q*(ε*P-C) < B(i,r)-ε*(r+1).

The answer takes the maximum of the resulting residue
thresholds, including zero and infinity.
-/
noncomputable def erdos_450.answer (ε : ℝ) (n : ℕ) : ℕ∞ := sorry

/--
How large must $y=y(\epsilon,n)$ be such that the number of integers in
$(x,x+y)$ with a divisor in $(n,2n)$ is at most $\epsilon y$?

The bound is required for every $x$ and every window length at least $y$, and
$y(\epsilon,n)$ is the least such threshold (or $\infty$ if there is none).
-/
theorem erdos_450 (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    windowThreshold ε n = erdos_450.answer ε n := by
  sorry

end Erdos450
