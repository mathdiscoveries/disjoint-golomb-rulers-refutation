/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` are adapted from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, commit
`599cfdfc8758`, Apache-2.0). Local additions and modifications place them in
`namespace DisjointGolombRulersRefutation` with self-contained `IsSidon` and add
the explicit counterexample sets (`dgrA0`, `dgrA1`), optimal rulers (`ruler0A`,
`ruler0B`), and monotonicity/translation/reflection lemmas.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions for Disjoint Golomb Rulers (`DisjointGolombRulersRefutation.Defs`)

Core definitions matching Xiu–Fan–Liang (2014, arXiv:1405.4535, Conjecture 1) and
Xu–Xiu–Fan–Liang (2024, arXiv:2409.14409, Conjecture 1), with `IsDGRFamily`, `HasDGRIn`,
and `IsLeastDGRScope` adapted from the upstream Google DeepMind Formal Conjectures
specification (`google-deepmind/formal-conjectures`, commit `599cfdfc8758`,
`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, Apache-2.0; zero imports):
* `IsSidon` (Golomb ruler / Sidon set predicate on `Set ℕ`),
* `IsDGRFamily` (a family of `I` pairwise disjoint `J`-mark Golomb rulers inside `A`),
* `HasDGRIn` (existence of such a family in `A`),
* `IsLeastDGRScope` (exact characterization of `H(I, J)` as the least positive integer `N`
  such that `{1, ..., N}` admits an `(I, J)`-DGR family),
* Explicit counterexample sets `dgrA0 = {1, ..., 47} \ {2}` (`|dgrA0| = 46`, for `(I, J) = (2, 9)`)
  and `dgrA1 = {1, ..., 58} \ {3, 56}` (`|dgrA1| = 56`, for `(I, J) = (1, 10)`).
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

instance instDecidableIsSidonFinset (r : Finset ℕ) : Decidable (IsSidon (r : Set ℕ)) := by
  unfold IsSidon
  infer_instance

instance instDecidableIsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) :
    Decidable (IsDGRFamily I J A R) := by
  unfold IsDGRFamily
  infer_instance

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

/-- Holding an `(I, J)`-DGR family is monotone in the ambient set `A`. -/
lemma hasDGRIn_mono {I J : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (h : HasDGRIn I J A) :
    HasDGRIn I J B := by
  obtain ⟨R, hc, hm, hd⟩ := h
  exact ⟨R, hc, fun r hr => ⟨(hm r hr).1.trans hAB, (hm r hr).2⟩, hd⟩

/-- Translation of a Sidon set by subtracting a lower bound preserves the Sidon property. -/
lemma isSidon_sub_const {S : Set ℕ} (hS : IsSidon S) {c : ℕ} (hle : ∀ x ∈ S, c ≤ x) :
    IsSidon ((fun x => x - c) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsum
  dsimp only at hsum
  have hca := hle a ha; have hcb := hle b hb; have hcx := hle x hx; have hcy := hle y hy
  rcases hS a ha b hb x hx y hy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Reflection `x ↦ M - x` of a Sidon set bounded above by `M` preserves the Sidon property. -/
lemma isSidon_reflect {S : Set ℕ} (hS : IsSidon S) {M : ℕ} (hle : ∀ x ∈ S, x ≤ M) :
    IsSidon ((fun x => M - x) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsum
  dsimp only at hsum
  have hca := hle a ha; have hcb := hle b hb; have hcx := hle x hx; have hcy := hle y hy
  rcases hS a ha b hb x hx y hy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end DisjointGolombRulersRefutation
