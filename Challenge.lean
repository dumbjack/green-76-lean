module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

open scoped Finset

namespace Green76

/--
`HitsRichRectangles k A A'` says that every closed axis-parallel rectangle that contains at least
$k$ points of $A$ also contains a point of $A'$.

For $a = (a_1, a_2)$ and $b = (b_1, b_2)$, `Set.Icc a b` is the rectangle
$[a_1, b_1] \times [a_2, b_2]$. It is empty if $a_1 > b_1$ or $a_2 > b_2$, and it can be a segment
or a point.
-/
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc a b} → ∃ p ∈ A', p ∈ Set.Icc a b

/--
If $A'$ is required to be a subset of $A$, then the answer to `green_76` is no, even with $1000$
replaced by any constant. [Gr24] attributes this remark to Alon. It follows from
[PT13, Lemma 4.1], which [Gr24] cites as Lemma 3.1, its number in the arXiv version.
-/
theorem green_76.variants.subset :
    ¬ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' ⊆ A, #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  sorry

end Green76
