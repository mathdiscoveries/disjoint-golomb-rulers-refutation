/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` and the open
conjecture statement negated by `not_disjoint_golomb_rulers` are adapted from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, commit
`599cfdfc8758`, Apache-2.0). Local additions and modifications place them in
`namespace DisjointGolombRulersRefutation`, supply self-contained `IsSidon`,
negate the upstream conjecture statement as `not_disjoint_golomb_rulers`, and
add the package-specific counterexample sets and optimal rulers (`dgrA0`,
`dgrA1`, `ruler0A`, `ruler0B`) together with all counterexample and refutation
statements and proofs.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Refutation of the Disjoint Golomb Rulers Conjecture (`DisjointGolombRulersRefutation`)

Standalone statement-first specification for the refutation of Conjecture 1 of
B. Xiu, C. Fan, and M. Liang (*On Disjoint Golomb Rulers*, arXiv:1405.4535, 2014) and
X. Xu, B. Xiu, C. Fan, and M. Liang (*Some constructive results on Disjoint Golomb Rulers*,
arXiv:2409.14409, 2024).

The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` and the conjecture
statement negated by `not_disjoint_golomb_rulers` come from the upstream Google DeepMind
Formal Conjectures specification (`google-deepmind/formal-conjectures`, commit
`599cfdfc8758`, `FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, Apache-2.0;
re-stated self-contained with zero imports of that repository), alongside self-contained
`IsSidon`. The remaining four definitions (`dgrA0`, `dgrA1`, `ruler0A`, `ruler0B`) and all
counterexample and refutation proofs (`not_disjoint_golomb_rulers`, `counterexample_two_nine`,
`counterexample_one_ten`, and supporting theorems) are introduced by this submission: `dgrA0`
and `dgrA1` are our explicit counterexample sets at `(2, 9)` and `(1, 10)`, and `ruler0A`,
`ruler0B` name the two optimal 9-mark Golomb rulers in `{0, ..., 44}` classified in
`classify_sidon9_Icc0_44`.
-/

@[expose] public section

namespace DisjointGolombRulersRefutation

open Finset

/-- A set `A` in an additive magma is a Sidon set (equivalently, when finite in `ℕ`, a Golomb
ruler) if every pairwise sum determines its summands up to order. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- A family of `I` pairwise disjoint `J`-mark Golomb rulers contained in the finite set `A`. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

/-- The set `A` contains `I` pairwise disjoint `J`-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

/-- The interval `{1, ..., N}` is the smallest positive interval admitting `I` disjoint
`J`-mark Golomb rulers (so `N = H(I, J)`). -/
def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

/-- The 46-element positive integer set `{1, ..., 47} \ {2}` refuting Conjecture 1 at
`(I, J) = (2, 9)`. -/
def dgrA0 : Finset ℕ := (Finset.Icc 1 47).erase 2

/-- The 56-element positive integer set `{1, ..., 58} \ {3, 56}` refuting Conjecture 1 at
`(I, J) = (1, 10)`. -/
def dgrA1 : Finset ℕ := ((Finset.Icc 1 58).erase 3).erase 56

/-- The two optimal 9-mark Golomb rulers in `{0, ..., 44}` (reflections of each other). -/
def ruler0A : Finset ℕ := {0, 1, 5, 12, 25, 27, 35, 41, 44}
def ruler0B : Finset ℕ := {0, 3, 9, 17, 19, 32, 39, 43, 44}

/-- Disproof of Conjecture 1 of Xiu–Fan–Liang (2014) and Xu–Xiu–Fan–Liang (2024). -/
theorem not_disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  sorry

/-- Explicit `(I, J) = (2, 9)` counterexample: `H(2, 9) ≤ 46`, and there is a positive set
of cardinality `H(2, 9)` admitting no pair of disjoint 9-mark Golomb rulers. -/
theorem counterexample_two_nine :
    ∃ N : ℕ, N ≤ 46 ∧ IsLeastDGRScope 2 9 N ∧
      ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧ ¬ HasDGRIn 2 9 A := by
  sorry

/-- Explicit `(I, J) = (1, 10)` counterexample: `H(1, 10) = 56`, yet the 56-element positive
set `dgrA1 = [1, 58] \ {3, 56}` contains no 10-mark Golomb ruler. -/
theorem counterexample_one_ten :
    IsLeastDGRScope 1 10 56 ∧
      (∀ a ∈ dgrA1, 0 < a) ∧ dgrA1.card = 56 ∧ ¬ HasDGRIn 1 10 dgrA1 := by
  sorry

/-- Upper bound `H(2, 9) ≤ 46`: `[1, 46]` contains two disjoint 9-mark Golomb rulers. -/
theorem hasDGRIn_two_nine_Icc46 : HasDGRIn 2 9 (Icc 1 46) := by
  sorry

/-- Lower bound `Y(2, 9) ≥ 47`: `dgrA0 = [1, 47] \ {2}` contains no two disjoint 9-mark
Golomb rulers. -/
theorem not_hasDGRIn_two_nine_dgrA0 : ¬ HasDGRIn 2 9 dgrA0 := by
  sorry

/-- Complete classification of 9-mark Golomb rulers in `{0, ..., 44}`: only `ruler0A` and
its reflection `ruler0B` exist. -/
theorem classify_sidon9_Icc0_44 {s : Finset ℕ} (hsub : s ⊆ Icc 0 44) (hcard : s.card = 9)
    (hS : IsSidon (s : Set ℕ)) : s = ruler0A ∨ s = ruler0B := by
  sorry

/-- Exact value `H(1, 9) = 45`. -/
theorem isLeastDGRScope_one_nine : IsLeastDGRScope 1 9 45 := by
  sorry

/-- Exact value `H(1, 10) = 56`. -/
theorem isLeastDGRScope_one_ten : IsLeastDGRScope 1 10 56 := by
  sorry

/-- Lower bound `Y(1, 10) ≥ 57`: `dgrA1 = [1, 58] \ {3, 56}` contains no 10-mark Golomb ruler. -/
theorem not_hasDGRIn_one_ten_dgrA1 : ¬ HasDGRIn 1 10 dgrA1 := by
  sorry

/-- Exact value `H(2, 9) = 46`. -/
theorem isLeastDGRScope_two_nine : IsLeastDGRScope 2 9 46 := by
  sorry

end DisjointGolombRulersRefutation
