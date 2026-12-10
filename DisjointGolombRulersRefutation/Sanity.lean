/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation

/-!
# Sanity and Non-Vacuity Checks (`DisjointGolombRulersRefutation.Sanity`)

Affirmative tests, negative tests, and concrete non-vacuity witnesses exercising the
eight listed definitions shared by `Challenge.lean` and `Solution.lean` (`IsSidon`,
`IsDGRFamily`, `HasDGRIn`, `IsLeastDGRScope`, `dgrA0`, `dgrA1`, `ruler0A`, `ruler0B`)
and every compared theorem's hypotheses (internal proof-engine definitions such as
`Core.MaskExact` lie outside this test set).
-/

@[expose] public section

namespace DisjointGolombRulersRefutation.Sanity

open Finset
open DisjointGolombRulersRefutation

/-- Affirmative test: `{1, 2, 5, 7}` is a 4-mark Golomb ruler (`IsSidon`). -/
theorem sanity_pos_isSidon_four :
    DisjointGolombRulersRefutation.IsSidon (({1, 2, 5, 7} : Finset ℕ) : Set ℕ) := by
  have hS : DisjointGolombRulersRefutation.IsSidon
      (([1, 2, 5, 7] : List ℕ).toFinset : Set ℕ) :=
    DisjointGolombRulersRefutation.Core.isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hEq : ([1, 2, 5, 7] : List ℕ).toFinset = ({1, 2, 5, 7} : Finset ℕ) := by decide
  rwa [hEq] at hS

/-- Negative test: `{1, 2, 3}` is not a Golomb ruler (`1 + 3 = 2 + 2`). -/
theorem sanity_neg_isSidon_ap3 :
    ¬ DisjointGolombRulersRefutation.IsSidon (({1, 2, 3} : Finset ℕ) : Set ℕ) := by
  intro h
  rcases h 1 (by simp) 2 (by simp) 3 (by simp) 2 (by simp) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    omega

/-- Affirmative test: `{{1, 2}, {3, 4}}` is a `(2, 2)`-DGR family in `{1, 2, 3, 4}`. -/
theorem sanity_pos_isDGRFamily_two_two :
    DisjointGolombRulersRefutation.IsDGRFamily 2 2 {1, 2, 3, 4} {{1, 2}, {3, 4}} := by
  have hS1 : DisjointGolombRulersRefutation.IsSidon (({1, 2} : Finset ℕ) : Set ℕ) := by
    have h := DisjointGolombRulersRefutation.Core.isSidon_of_listDiffs_nodup
      (l := [1, 2]) (by decide) (by decide)
    have hEq : ([1, 2] : List ℕ).toFinset = ({1, 2} : Finset ℕ) := by decide
    rwa [hEq] at h
  have hS2 : DisjointGolombRulersRefutation.IsSidon (({3, 4} : Finset ℕ) : Set ℕ) := by
    have h := DisjointGolombRulersRefutation.Core.isSidon_of_listDiffs_nodup
      (l := [3, 4]) (by decide) (by decide)
    have hEq : ([3, 4] : List ℕ).toFinset = ({3, 4} : Finset ℕ) := by decide
    rwa [hEq] at h
  refine ⟨by decide, ?_, by decide⟩
  intro r hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨by decide, by decide, hS1⟩
  · exact ⟨by decide, by decide, hS2⟩

/-- Negative test: overlapping rulers `{{1, 2}, {2, 3}}` are not a DGR family. -/
theorem sanity_neg_isDGRFamily_overlap :
    ¬ DisjointGolombRulersRefutation.IsDGRFamily 2 2 {1, 2, 3} {{1, 2}, {2, 3}} := by
  rintro ⟨_, _, hdisj⟩
  have h := hdisj {1, 2} (by simp) {2, 3} (by simp) (by decide)
  exact Finset.disjoint_left.1 h (by decide : (2 : ℕ) ∈ ({1, 2} : Finset ℕ)) (by decide)

/-- Affirmative test: `HasDGRIn 1 3 (Icc 1 4)` holds via `{1, 2, 4}`. -/
theorem sanity_pos_hasDGRIn_one_three :
    DisjointGolombRulersRefutation.HasDGRIn 1 3 (Finset.Icc 1 4) := by
  have hS : DisjointGolombRulersRefutation.IsSidon (({1, 2, 4} : Finset ℕ) : Set ℕ) := by
    have h := DisjointGolombRulersRefutation.Core.isSidon_of_listDiffs_nodup
      (l := [1, 2, 4]) (by decide) (by decide)
    have hEq : ([1, 2, 4] : List ℕ).toFinset = ({1, 2, 4} : Finset ℕ) := by decide
    rwa [hEq] at h
  refine ⟨{{1, 2, 4}}, by decide, ?_, by decide⟩
  intro r hr
  simp only [mem_singleton] at hr
  subst hr
  exact ⟨by decide, by decide, hS⟩

/-- Negative test: `¬ HasDGRIn 1 3 (Icc 1 3)` since `{1, 2, 3}` has a repeated difference. -/
theorem sanity_neg_hasDGRIn_one_three_Icc3 :
    ¬ DisjointGolombRulersRefutation.HasDGRIn 1 3 (Finset.Icc 1 3) := by
  rintro ⟨R, hcard, hmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hcard
  obtain ⟨hsub, hrc, hS⟩ := hmem r (by simp)
  have heq : r = Finset.Icc 1 3 := Finset.eq_of_subset_of_card_le hsub (by simp [hrc])
  rw [heq] at hS
  rcases hS 1 (by simp) 2 (by simp) 3 (by simp) 2 (by simp) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    omega

/-- Affirmative test: `IsLeastDGRScope 1 3 4` (`H(1, 3) = 4`). -/
theorem sanity_pos_isLeastDGRScope_one_three :
    DisjointGolombRulersRefutation.IsLeastDGRScope 1 3 4 := by
  refine ⟨by omega, sanity_pos_hasDGRIn_one_three, ?_⟩
  intro M hMpos hMlt h
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 3 := Finset.Icc_subset_Icc_right (by omega)
  exact sanity_neg_hasDGRIn_one_three_Icc3 (hasDGRIn_mono hsub h)

/-- Negative test: `¬ IsLeastDGRScope 1 3 3`. -/
theorem sanity_neg_isLeastDGRScope_one_three_3 :
    ¬ DisjointGolombRulersRefutation.IsLeastDGRScope 1 3 3 :=
  fun h => sanity_neg_hasDGRIn_one_three_Icc3 h.2.1

/-- Affirmative test: `dgrA0` has cardinality 46 and `2 ∉ dgrA0`. -/
theorem sanity_pos_dgrA0_card :
    DisjointGolombRulersRefutation.dgrA0.card = 46 ∧ 2 ∉ DisjointGolombRulersRefutation.dgrA0 :=
  ⟨dgrA0_card, by simp [dgrA0]⟩

/-- Negative test: `dgrA0 ≠ Finset.Icc 1 46`. -/
theorem sanity_neg_dgrA0_ne_Icc :
    DisjointGolombRulersRefutation.dgrA0 ≠ Finset.Icc 1 46 := by
  intro h
  have h2 : 2 ∈ DisjointGolombRulersRefutation.dgrA0 := h ▸ Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact (Finset.mem_erase.1 h2).1 rfl

/-- Affirmative test: `dgrA1` has cardinality 56, `3 ∉ dgrA1`, and `56 ∉ dgrA1`. -/
theorem sanity_pos_dgrA1_card :
    DisjointGolombRulersRefutation.dgrA1.card = 56 ∧
      3 ∉ DisjointGolombRulersRefutation.dgrA1 ∧
      56 ∉ DisjointGolombRulersRefutation.dgrA1 :=
  ⟨dgrA1_card, by simp [dgrA1], by simp [dgrA1]⟩

/-- Negative test: `dgrA1 ≠ Finset.Icc 1 56`. -/
theorem sanity_neg_dgrA1_ne_Icc :
    DisjointGolombRulersRefutation.dgrA1 ≠ Finset.Icc 1 56 := by
  intro h
  have h3 : 3 ∈ DisjointGolombRulersRefutation.dgrA1 := h ▸ Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact (Finset.mem_erase.1 (Finset.mem_erase.1 h3).2).1 rfl

/-- Affirmative test on `ruler0A` and `ruler0B`: both have cardinality 9 and span `0` to `44`. -/
theorem sanity_pos_rulers_card :
    DisjointGolombRulersRefutation.ruler0A.card = 9 ∧
      DisjointGolombRulersRefutation.ruler0B.card = 9 ∧
      0 ∈ DisjointGolombRulersRefutation.ruler0A ∧
      44 ∈ DisjointGolombRulersRefutation.ruler0B := by
  decide

/-- Negative test on `ruler0A` and `ruler0B`: they are distinct finsets. -/
theorem sanity_neg_rulers_distinct :
    DisjointGolombRulersRefutation.ruler0A ≠ DisjointGolombRulersRefutation.ruler0B := by
  decide

/-- Concrete non-vacuity witness for `classify_sidon9_Icc0_44`: `ruler0A` satisfies all
hypotheses (`ruler0A ⊆ Icc 0 44`, `ruler0A.card = 9`, `IsSidon (ruler0A : Set ℕ)`). -/
theorem classify_sidon9_Icc0_44_nonvacuous :
    ∃ (s : Finset ℕ) (_ : s ⊆ Finset.Icc 0 44) (_ : s.card = 9)
      (_ : DisjointGolombRulersRefutation.IsSidon (s : Set ℕ)), True := by
  have hS : DisjointGolombRulersRefutation.IsSidon
      (([0, 1, 5, 12, 25, 27, 35, 41, 44] : List ℕ).toFinset : Set ℕ) :=
    DisjointGolombRulersRefutation.Core.isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hEq : ([0, 1, 5, 12, 25, 27, 35, 41, 44] : List ℕ).toFinset =
      DisjointGolombRulersRefutation.ruler0A := by decide
  rw [hEq] at hS
  have hsub : DisjointGolombRulersRefutation.ruler0A ⊆ Finset.Icc 0 44 := by
    intro x hx
    simp only [DisjointGolombRulersRefutation.ruler0A, mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    omega
  exact ⟨DisjointGolombRulersRefutation.ruler0A, hsub, by decide, hS, trivial⟩

end DisjointGolombRulersRefutation.Sanity
