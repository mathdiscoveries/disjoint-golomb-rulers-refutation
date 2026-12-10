/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Core
public import DisjointGolombRulersRefutation.Certs.A_42_43rest
public import DisjointGolombRulersRefutation.Certs.A_43_1
public import DisjointGolombRulersRefutation.Certs.A_44_1_g8_2a
public import DisjointGolombRulersRefutation.Certs.A_44_1_g8_2b
public import DisjointGolombRulersRefutation.Certs.A_44_1_g8_3
public import DisjointGolombRulersRefutation.Certs.A_44_1_g8_4
public import DisjointGolombRulersRefutation.Certs.A_44_1_g8_rest
public import DisjointGolombRulersRefutation.Certs.A_44_2_g8_3
public import DisjointGolombRulersRefutation.Certs.A_44_2_g8_rest
public import DisjointGolombRulersRefutation.Certs.A_44_rest
public import DisjointGolombRulersRefutation.Certs.B_04
public import DisjointGolombRulersRefutation.Certs.B_05
public import DisjointGolombRulersRefutation.Certs.B_06
public import DisjointGolombRulersRefutation.Certs.B_rest

@[expose] public section

namespace DisjointGolombRulersRefutation.Certs

open DisjointGolombRulersRefutation.Core

lemma certA_all {L g1 g8 g2 : ℕ}
    (hL_lo : 42 ≤ L) (hL_hi : L ≤ 44)
    (hg1_lo : 1 ≤ g1) (hg1_lt : g1 < g8) (hs1 : g1 + g8 ≤ 3 * L - 120)
    (hg2_lo : 1 ≤ g2) (hg2_hi : g2 + 1 ≤ 6 * L - 231 - 3 * (g1 + g8)) :
    checkAForLg1g8g2 L g1 g8 g2 = true := by
  have hL : L = 42 ∨ L = 43 ∨ L = 44 := by omega
  rcases hL with rfl | rfl | rfl
  · have hg1 : g1 = 1 ∨ g1 = 2 := by omega
    rcases hg1 with rfl | rfl
    · have h := allRange_eq_true certA_42_1 (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 42 - 231 < 3 * (1 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)
    · have h := allRange_eq_true certA_42_2 (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 42 - 231 < 3 * (2 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)
  · have hg1 : g1 = 1 ∨ g1 = 2 ∨ g1 = 3 ∨ g1 = 4 := by omega
    have hstep : checkAForLg1 43 g1 = true := by
      rcases hg1 with rfl | rfl | rfl | rfl
      · exact certA_43_1
      · exact certA_43_2
      · exact certA_43_3
      · exact certA_43_4
    have h := allRange_eq_true hstep (x := g8) (by omega) (by omega)
    unfold checkAForLg1g8 at h; dsimp only at h
    have hc : ¬ (6 * 43 - 231 < 3 * (g1 + g8) + 2) := by omega
    simp only [hc, ↓reduceIte] at h
    exact allRange_eq_true h (by omega) (by omega)
  · have hg1 : g1 = 1 ∨ g1 = 2 ∨ g1 = 3 ∨ g1 = 4 ∨ g1 = 5 := by omega
    rcases hg1 with rfl | rfl | rfl | rfl | rfl
    · by_cases hg8_2 : g8 = 2
      · subst hg8_2
        by_cases hg2_le : g2 ≤ 6
        · exact allRange_eq_true certA_44_1_2a (by omega) (by omega)
        · exact allRange_eq_true certA_44_1_2b (by omega) (by omega)
      · have h : checkAForLg1g8 44 1 g8 = true := by
          by_cases hg8_3 : g8 = 3
          · subst hg8_3; exact certA_44_1_3
          · by_cases hg8_4 : g8 = 4
            · subst hg8_4; exact certA_44_1_4
            · exact allRange_eq_true certA_44_1_rest (x := g8) (by omega) (by omega)
        unfold checkAForLg1g8 at h; dsimp only at h
        have hc : ¬ (6 * 44 - 231 < 3 * (1 + g8) + 2) := by omega
        simp only [hc, ↓reduceIte] at h
        exact allRange_eq_true h (by omega) (by omega)
    · have h : checkAForLg1g8 44 2 g8 = true := by
        by_cases hg8_3 : g8 = 3
        · subst hg8_3; exact certA_44_2_3
        · exact allRange_eq_true certA_44_2_rest (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 44 - 231 < 3 * (2 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)
    · have h := allRange_eq_true certA_44_3 (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 44 - 231 < 3 * (3 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)
    · have h := allRange_eq_true certA_44_4 (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 44 - 231 < 3 * (4 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)
    · have h := allRange_eq_true certA_44_5 (x := g8) (by omega) (by omega)
      unfold checkAForLg1g8 at h; dsimp only at h
      have hc : ¬ (6 * 44 - 231 < 3 * (5 + g8) + 2) := by omega
      simp only [hc, ↓reduceIte] at h
      exact allRange_eq_true h (by omega) (by omega)

lemma certB_all {g1 g8 : ℕ} (hg1_lo : 4 ≤ g1) (hg8_lo : 1 ≤ g8) (hs1 : g1 + g8 ≤ 15) :
    checkBForG1g8 g1 g8 = true := by
  have h1 : checkBForG1 g1 = true := by
    have hg1 : g1 = 4 ∨ g1 = 5 ∨ g1 = 6 ∨ g1 = 7 ∨ g1 = 8 ∨ g1 = 9 ∨
        g1 = 10 ∨ g1 = 11 ∨ g1 = 12 ∨ g1 = 13 ∨ g1 = 14 := by omega
    rcases hg1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certB_4
    · exact certB_5
    · exact certB_6
    · exact certB_7
    · exact certB_8
    · exact certB_9
    · exact certB_10
    · exact certB_11
    · exact certB_12
    · exact certB_13
    · exact certB_14
  exact allRange_eq_true h1 (by omega) (by omega)

end DisjointGolombRulersRefutation.Certs
