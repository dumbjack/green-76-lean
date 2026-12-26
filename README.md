# Ben Green's Open Problem #76 — Subset Variant (Lean 4)

A Lean 4 (`v4.36.0`) formalization of the subset variant of Ben Green's Open Problem #76 (`Green76.green_76.variants.subset`), matching `FormalConjectures/GreensOpenProblems/76.lean` in `google-deepmind/formal-conjectures`.

## Main Result

```lean
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ lo hi : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc lo hi} →
    ∃ p ∈ A', p ∈ Set.Icc lo hi

theorem green_76.variants.subset :
    ¬ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' ⊆ A, #A' ≤ #A / 2 ∧ HitsRichRectangles k A A'
```

## Proof Overview

The proof formalizes Lemma 4.1 of János Pach and Gábor Tardos, *Tight lower bounds for the size of $\varepsilon$-nets*, J. Amer. Math. Soc. 26(3) (2013), 645–658 (`arXiv:1012.1240`, Lemma 3.1), using a self-contained finite `Finset`/`ℕ` counting argument:

1. **Dyadic binary embedding**: Each bit-matrix $d : \operatorname{Fin} n \to \operatorname{Fin} T \to \operatorname{Bool}$ defines $n$ distinct points $p_i = (\operatorname{binVal}_T(d_i), i) \in \mathbb{R}^2$. Any prefix $w : \operatorname{Fin} t \to \operatorname{Bool}$ and index interval $[a, b]$ corresponds to an axis-aligned rectangle whose points in $A$ are precisely those with $y \in [a, b]$, prefix $w$, and $t$-th bit `false`.
2. **Greedy disjoint block partition**: For a fixed candidate subset $I \subseteq \operatorname{Fin} n$ with $|I| \le n / 2$ and fixed first $t$ bits $d_0$, each fiber $H(w) \setminus I$ is partitioned into consecutive blocks of $k$ non-$I$ points. At least $n / (12k)$ of these blocks have total size $< 4k$.
3. **Multi-stage survival & union bound**: Using an exact avoidance identity over pairwise disjoint sets (`card_avoid_disjoint_sets`), each stage multiplies the number of surviving matrices by at most $2^n (1 - 2^{-4k})^{n/(12k)}$. Choosing $T = 12k \cdot 2^{4k}$ and $n = 48k \cdot 2^T$, an elementary Bernoulli inequality in $\mathbb{N}$ (`2 * (q - 1)^q < q^q`) shows that the union over all $|I| \le n / 2$ covers strictly fewer than $2^{Tn}$ matrices, yielding a point set $A$ with no valid half-size hitting subset $A' \subseteq A$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Build**: `lake build Challenge Solution` (0 `sorry`, 0 warnings in `Solution.lean`)

## Author & License

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao)
- **License**: Apache-2.0 (see `LICENSE`)

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
