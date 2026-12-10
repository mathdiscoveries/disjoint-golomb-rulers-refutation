/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Defs
public import DisjointGolombRulersRefutation.Core
public import DisjointGolombRulersRefutation.Certs.All29
public import Mathlib.Tactic.FinCases

/-!
# Pure-Kernel `(I = 2, J = 9)` Refutation (`DisjointGolombRulersRefutation.Refute29`)

Proves with zero `sorry`, zero `native_decide`, and standard axioms only:
* `classify_sidon9_Icc0_44`: complete classification of 9-mark Golomb rulers in `[0, 44]`
  (`ruler0A` and its reflection `ruler0B`),
* `isLeastDGRScope_one_nine`: `H(1, 9) = 45`,
* `hasDGRIn_two_nine_Icc46`: `H(2, 9) ≤ 46`,
* `not_hasDGRIn_two_nine_dgrA0`: `¬ HasDGRIn 2 9 dgrA0` (`|dgrA0| = 46`, `dgrA0 = [1, 47] \ {2}`),
* `counterexample_two_nine`: explicit `(2, 9)` counterexample at `|A| = H(2, 9)`,
* `not_disjoint_golomb_rulers`: refutation of Xiu–Fan–Liang (2014) / Xu–Xiu–Fan–Liang (2024)
  Conjecture 1.
-/

@[expose] public section

namespace DisjointGolombRulersRefutation

open Finset
open DisjointGolombRulersRefutation.Core
open DisjointGolombRulersRefutation.Certs

private lemma dgr9_not_le_sub_add {x y z : ℕ} (h1 : x < y) (h2 : y < z) :
    ¬ (z ≤ z - y + x) := by omega

private lemma dgr9_not_lt_add3 {A B C x y : ℕ} (h : B + C + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C + 2) := by omega

private lemma dgr9_le_sub3 {A B C x y : ℕ} (h : B + C + (x + y) ≤ A) :
    y ≤ A - B - C - x := by omega

private lemma dgr9_not_lt_add4 {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C1 + C2 + 2) := by omega

private lemma dgr9_le_sub4_1 {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hy : 1 ≤ y) : x ≤ A - B - C1 - C2 - 1 := by omega

private lemma dgr9_le_sub4_2 {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A) :
    y ≤ A - B - C1 - C2 - x := by omega

private lemma dgr9_certA_args {L a1 a2 a6 a7 : ℕ}
    (h01 : 0 < a1) (h12 : a1 < a2) (_h17 : a1 < a7) (h78 : a7 < L) (ha8 : L ≤ 44) (hsym : a1 < L - a7)
    (_hb6 : 21 ≤ a7 - a1) (hbo2 : 3 ≤ a1 + (L - a7))
    (hbo4 : 10 ≤ a1 + (L - a7) + (a2 - a1) + (a7 - a6))
    (hlin1 : 120 + a1 + (L - a7) ≤ 3 * L)
    (hlin2 : 231 + 3 * (a1 + (L - a7)) + ((a2 - a1) + (a7 - a6)) ≤ 6 * L)
    (h67 : a6 < a7) :
    42 ≤ L ∧ L ≤ 44 ∧ 1 ≤ a1 ∧ a1 < L - a7 ∧ a1 + (L - a7) ≤ 3 * L - 120 ∧
      1 ≤ a2 - a1 ∧ a2 - a1 + 1 ≤ 6 * L - 231 - 3 * (a1 + (L - a7)) := by omega

private lemma dgr9_certB_args {a1 a7 : ℕ}
    (ha1 : 4 ≤ a1) (h78 : a7 < 45)
    (hlin1 : 120 + a1 + (45 - a7) ≤ 3 * 45) :
    4 ≤ a1 ∧ 1 ≤ 45 - a7 ∧ a1 + (45 - a7) ≤ 15 := by omega

lemma factA_seq {a : Fin 9 → ℕ} (hmono : StrictMono a) (hS : IsSidon (Set.range a))
    (ha0 : a 0 = 0) (ha8 : a 8 ≤ 44) (hsym : a 1 < a 8 - a 7) :
    a 8 = 44 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 12 ∧ a 4 = 25 ∧ a 5 = 27 ∧ a 6 = 35 ∧ a 7 = 41 := by
  have h01 : a 0 < a 1 := hmono (by decide)
  have h12 : a 1 < a 2 := hmono (by decide)
  have h23 : a 2 < a 3 := hmono (by decide)
  have h34 : a 3 < a 4 := hmono (by decide)
  have h45 : a 4 < a 5 := hmono (by decide)
  have h56 : a 5 < a 6 := hmono (by decide)
  have h67 : a 6 < a 7 := hmono (by decide)
  have h78 : a 7 < a 8 := hmono (by decide)
  obtain ⟨hb6, hb4, hb2, hbo2, hbo4, hlin1, hlin2, hlin3⟩ := sidon9_linear_bounds hmono hS ha0
  rw [ha0, Nat.sub_zero] at hbo2 hbo4 hlin1 hlin2 hlin3
  set L := a 8
  have hca := dgr9_certA_args (ha0 ▸ h01) h12 (hmono (by decide : (1 : Fin 9) < 7)) h78 ha8 hsym hb6 hbo2 hbo4
    (by simpa [Nat.add_assoc] using hlin1) hlin2 h67
  have hchk : checkAForLg1g8g2 L (a 1) (L - a 7) (a 2 - a 1) = true :=
    certA_all hca.1 hca.2.1 hca.2.2.1 hca.2.2.2.1 hca.2.2.2.2.1 hca.2.2.2.2.2.1 hca.2.2.2.2.2.2
  have hLpos : 0 < L := lt_trans (ha0 ▸ h01) (hmono (by decide : (1 : Fin 9) < 8))
  have h2_if1 : ¬ (L ≤ L - a 7 + a 1) := dgr9_not_le_sub_add (hmono (by decide : (1 : Fin 9) < 7)) h78
  have ha7_eq : L - (L - a 7) = a 7 := Nat.sub_sub_self (le_of_lt h78)
  have h71_notlt : ¬ (a 7 - a 1 < 21) := Nat.not_lt.mpr hb6
  have hg2_lo : 1 ≤ a 2 - a 1 := Nat.sub_pos_of_lt h12
  have hg7_lo : 1 ≤ a 7 - a 6 := Nat.sub_pos_of_lt h67
  have h2_if3 : ¬ (6 * L - 231 < 3 * (a 1 + (L - a 7)) + 2) :=
    dgr9_not_lt_add3 hlin2 hg2_lo hg7_lo
  have ha2_eq : a 1 + (a 2 - a 1) = a 2 := Nat.add_sub_of_le (le_of_lt h12)
  have h72_notle : ¬ (a 7 ≤ a 2) := Nat.not_le.mpr (hmono (by decide : (2 : Fin 9) < 7))
  have hg7_hi : a 7 - a 6 ≤ 6 * L - 231 - 3 * (a 1 + (L - a 7)) - (a 2 - a 1) :=
    dgr9_le_sub3 hlin2
  have ha6_eq : a 7 - (a 7 - a 6) = a 6 := Nat.sub_sub_self (le_of_lt h67)
  have h4_if1_lt : ¬ (a 7 ≤ a 7 - a 6 + a 2) := dgr9_not_le_sub_add (hmono (by decide : (2 : Fin 9) < 6)) h67
  have h4_if2 : ¬ (a 6 - a 2 < 10) := Nat.not_lt.mpr hb4
  have hg3_lo : 1 ≤ a 3 - a 2 := Nat.sub_pos_of_lt h23
  have hg6_lo : 1 ≤ a 6 - a 5 := Nat.sub_pos_of_lt h56
  have h4_if3 : ¬ (10 * L - 351 < 6 * (a 1 + (L - a 7)) + 3 * ((a 2 - a 1) + (a 7 - a 6)) + 2) :=
    dgr9_not_lt_add4 hlin3 hg3_lo hg6_lo
  have hg3_hi : a 3 - a 2 ≤ 10 * L - 351 - 6 * (a 1 + (L - a 7)) -
      3 * ((a 2 - a 1) + (a 7 - a 6)) - 1 :=
    dgr9_le_sub4_1 hlin3 hg6_lo
  have ha3_eq : a 2 + (a 3 - a 2) = a 3 := Nat.add_sub_of_le (le_of_lt h23)
  have h63_notle : ¬ (a 6 ≤ a 3) := Nat.not_le.mpr (hmono (by decide : (3 : Fin 9) < 6))
  have hg6_hi : a 6 - a 5 ≤ 10 * L - 351 - 6 * (a 1 + (L - a 7)) -
      3 * ((a 2 - a 1) + (a 7 - a 6)) - (a 3 - a 2) :=
    dgr9_le_sub4_2 hlin3
  have ha5_eq : a 6 - (a 6 - a 5) = a 5 := Nat.sub_sub_self (le_of_lt h56)
  have h6_if1_lt : ¬ (a 6 ≤ a 6 - a 5 + a 3) := dgr9_not_le_sub_add (hmono (by decide : (3 : Fin 9) < 5)) h56
  have h6_if2 : ¬ (a 5 - a 3 < 3) := Nat.not_lt.mpr hb2
  have ha4_lo : a 3 + 1 ≤ a 4 := h34
  have ha4_hi : a 4 ≤ a 5 - 1 := Nat.le_sub_one_of_lt h45
  have hne78 : a 7 ≠ a 8 := ne_of_lt h78
  have hne21 : a 2 ≠ a 1 := ne_of_gt h12
  have hne67 : a 6 ≠ a 7 := ne_of_lt h67
  have hne32 : a 3 ≠ a 2 := ne_of_gt h23
  have hne56 : a 5 ≠ a 6 := ne_of_lt h56
  have hne43 : a 4 ≠ a 3 := ne_of_gt h34
  have hne45 : a 4 ≠ a 5 := ne_of_lt h45
  have hne_ij : ∀ {i j : Fin 9}, i ≠ j → a i ≠ a j := fun hij h => hij (hmono.injective h)
  have hm0_nd : ([0, L] : List ℕ).Nodup := by
    simp [ne_of_lt hLpos]
  have ha1_not : a 1 ∉ ([0, L] : List ℕ) := by
    simp [L, ← ha0, hne_ij (by decide : (1 : Fin 9) ≠ 0), hne_ij (by decide : (1 : Fin 9) ≠ 8)]
  have hm1_nd : (a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha1_not, hm0_nd⟩
  have ha7_not : a 7 ∉ a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (7 : Fin 9) ≠ 1), hne_ij (by decide : (7 : Fin 9) ≠ 0),
      hne_ij (by decide : (7 : Fin 9) ≠ 8)]
  have hm2_nd : (a 7 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha7_not, hm1_nd⟩
  have ha2_not : a 2 ∉ a 7 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (2 : Fin 9) ≠ 7), hne_ij (by decide : (2 : Fin 9) ≠ 1),
      hne_ij (by decide : (2 : Fin 9) ≠ 0), hne_ij (by decide : (2 : Fin 9) ≠ 8)]
  have hm3_nd : (a 2 :: a 7 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha2_not, hm2_nd⟩
  have ha6_not : a 6 ∉ a 2 :: a 7 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (6 : Fin 9) ≠ 2), hne_ij (by decide : (6 : Fin 9) ≠ 7),
      hne_ij (by decide : (6 : Fin 9) ≠ 1), hne_ij (by decide : (6 : Fin 9) ≠ 0),
      hne_ij (by decide : (6 : Fin 9) ≠ 8)]
  have hm4_nd : (a 6 :: a 2 :: a 7 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha6_not, hm3_nd⟩
  have ha3_not : a 3 ∉ a 6 :: a 2 :: a 7 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (3 : Fin 9) ≠ 6), hne_ij (by decide : (3 : Fin 9) ≠ 2),
      hne_ij (by decide : (3 : Fin 9) ≠ 7), hne_ij (by decide : (3 : Fin 9) ≠ 1),
      hne_ij (by decide : (3 : Fin 9) ≠ 0), hne_ij (by decide : (3 : Fin 9) ≠ 8)]
  have hm5_nd : (a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha3_not, hm4_nd⟩
  have ha5_not : a 5 ∉ a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (5 : Fin 9) ≠ 3), hne_ij (by decide : (5 : Fin 9) ≠ 6),
      hne_ij (by decide : (5 : Fin 9) ≠ 2), hne_ij (by decide : (5 : Fin 9) ≠ 7),
      hne_ij (by decide : (5 : Fin 9) ≠ 1), hne_ij (by decide : (5 : Fin 9) ≠ 0),
      hne_ij (by decide : (5 : Fin 9) ≠ 8)]
  have hm6_nd : (a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha5_not, hm5_nd⟩
  have ha4_not : a 4 ∉ a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (4 : Fin 9) ≠ 5), hne_ij (by decide : (4 : Fin 9) ≠ 3),
      hne_ij (by decide : (4 : Fin 9) ≠ 6), hne_ij (by decide : (4 : Fin 9) ≠ 2),
      hne_ij (by decide : (4 : Fin 9) ≠ 7), hne_ij (by decide : (4 : Fin 9) ≠ 1),
      hne_ij (by decide : (4 : Fin 9) ≠ 0), hne_ij (by decide : (4 : Fin 9) ≠ 8)]
  have hm0_sub : ∀ m ∈ ([0, L] : List ℕ), m ∈ Set.range a := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨0, ha0⟩
    · exact ⟨8, rfl⟩
  have hm1_sub : ∀ m ∈ a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨1, rfl⟩; exact hm0_sub m hm
  have hm2_sub : ∀ m ∈ a 7 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨7, rfl⟩; exact hm1_sub m hm
  have hm3_sub : ∀ m ∈ a 2 :: a 7 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨2, rfl⟩; exact hm2_sub m hm
  have hm4_sub : ∀ m ∈ a 6 :: a 2 :: a 7 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨6, rfl⟩; exact hm3_sub m hm
  have hm5_sub : ∀ m ∈ a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨3, rfl⟩; exact hm4_sub m hm
  have hm6_sub : ∀ m ∈ a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨5, rfl⟩; exact hm5_sub m hm
  have hu0 : MaskExact [0, L] (2 ^ L) := maskExact_pair hLpos
  unfold checkAForLg1g8g2 at hchk
  dsimp only at hchk
  obtain ⟨u1, hadd1, hu1⟩ := addMark_sound hS hm0_nd hm0_sub ⟨1, rfl⟩ ha1_not hu0
  rw [hadd1] at hchk
  dsimp only at hchk
  have hb_g8 : hasBit u1 (L - a 7) = false := by
    have h := hasBit_false_of_fresh hS hm1_sub hu1 ⟨7, rfl⟩ ⟨8, rfl⟩ hne78 ha7_not
    rwa [absDiff_eq_sub h78.le] at h
  have h2_if2 : (a 7 - a 1 < 21 || hasBit u1 (L - a 7)) = false := by
    rw [hb_g8, Bool.or_false]; exact decide_eq_false h71_notlt
  simp only [h2_if1, ↓reduceIte, ha7_eq, h2_if2, Bool.false_eq_true] at hchk
  obtain ⟨u2, hadd2, hu2⟩ := addMark_sound hS hm1_nd hm1_sub ⟨7, rfl⟩ ha7_not hu1
  rw [hadd2] at hchk
  dsimp only at hchk
  simp only [h2_if3, ↓reduceIte] at hchk
  have hb_g2 : hasBit u2 (a 2 - a 1) = false := by
    have h := hasBit_false_of_fresh hS hm2_sub hu2 ⟨2, rfl⟩ ⟨1, rfl⟩ hne21 ha2_not
    rwa [absDiff_comm, absDiff_eq_sub h12.le] at h
  have h3_if : (a 7 ≤ a 2 || hasBit u2 (a 2 - a 1)) = false := by
    rw [hb_g2, Bool.or_false]; exact decide_eq_false h72_notle
  simp only [ha2_eq, h3_if, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨u3, hadd3, hu3⟩ := addMark_sound hS hm2_nd hm2_sub ⟨2, rfl⟩ ha2_not hu2
  rw [hadd3] at hchk
  dsimp only at hchk
  have h4 := allRange_eq_true hchk (x := a 7 - a 6) hg7_lo hg7_hi
  have hb_g7 : hasBit u3 (a 7 - a 6) = false := by
    have h := hasBit_false_of_fresh hS hm3_sub hu3 ⟨6, rfl⟩ ⟨7, rfl⟩ hne67 ha6_not
    rwa [absDiff_eq_sub h67.le] at h
  have h4_if1 : (a 7 ≤ a 7 - a 6 + a 2 || hasBit u3 (a 7 - a 6)) = false := by
    rw [hb_g7, Bool.or_false]; exact decide_eq_false h4_if1_lt
  simp only [h4_if1, Bool.false_eq_true, ↓reduceIte, ha6_eq, h4_if2] at h4
  obtain ⟨u4, hadd4, hu4⟩ := addMark_sound hS hm3_nd hm3_sub ⟨6, rfl⟩ ha6_not hu3
  rw [hadd4] at h4
  dsimp only at h4
  simp only [h4_if3, ↓reduceIte] at h4
  have h5 := allRange_eq_true h4 (x := a 3 - a 2) hg3_lo hg3_hi
  have hb_g3 : hasBit u4 (a 3 - a 2) = false := by
    have h := hasBit_false_of_fresh hS hm4_sub hu4 ⟨3, rfl⟩ ⟨2, rfl⟩ hne32 ha3_not
    rwa [absDiff_comm, absDiff_eq_sub h23.le] at h
  have h5_if : (a 6 ≤ a 3 || hasBit u4 (a 3 - a 2)) = false := by
    rw [hb_g3, Bool.or_false]; exact decide_eq_false h63_notle
  simp only [ha3_eq, h5_if, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨u5, hadd5, hu5⟩ := addMark_sound hS hm4_nd hm4_sub ⟨3, rfl⟩ ha3_not hu4
  rw [hadd5] at h5
  dsimp only at h5
  have h6 := allRange_eq_true h5 (x := a 6 - a 5) hg6_lo hg6_hi
  have hb_g6 : hasBit u5 (a 6 - a 5) = false := by
    have h := hasBit_false_of_fresh hS hm5_sub hu5 ⟨5, rfl⟩ ⟨6, rfl⟩ hne56 ha5_not
    rwa [absDiff_eq_sub h56.le] at h
  have h6_if1 : (a 6 ≤ a 6 - a 5 + a 3 || hasBit u5 (a 6 - a 5)) = false := by
    rw [hb_g6, Bool.or_false]; exact decide_eq_false h6_if1_lt
  simp only [h6_if1, Bool.false_eq_true, ↓reduceIte, ha5_eq, h6_if2] at h6
  obtain ⟨u6, hadd6, hu6⟩ := addMark_sound hS hm5_nd hm5_sub ⟨5, rfl⟩ ha5_not hu5
  rw [hadd6] at h6
  dsimp only at h6
  have h7 := allRange_eq_true h6 (x := a 4) ha4_lo ha4_hi
  have hb_g4 : hasBit u6 (a 4 - a 3) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨3, rfl⟩ hne43 ha4_not
    rwa [absDiff_comm, absDiff_eq_sub h34.le] at h
  have hb_g5 : hasBit u6 (a 5 - a 4) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨5, rfl⟩ hne45 ha4_not
    rwa [absDiff_eq_sub h45.le] at h
  simp only [hb_g4, hb_g5, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h7
  obtain ⟨u7, hadd7, -⟩ := addMark_sound hS hm6_nd hm6_sub ⟨4, rfl⟩ ha4_not hu6
  rw [hadd7] at h7
  simp only [Bool.and_eq_true, beq_iff_eq] at h7
  exact ⟨h7.1.1.1.1.1.1.1, h7.1.1.1.1.1.1.2, h7.1.1.1.1.1.2, h7.1.1.1.1.2,
    h7.1.1.1.2, h7.1.1.2, h7.1.2, h7.2⟩

lemma factB_seq {a : Fin 9 → ℕ} (hmono : StrictMono a) (hS : IsSidon (Set.range a))
    (ha0 : a 0 = 0) (ha8 : a 8 = 45) (hforb : ∀ i : Fin 9, isForbB (a i) = false) :
    False := by
  have h01 : a 0 < a 1 := hmono (by decide)
  have h12 : a 1 < a 2 := hmono (by decide)
  have h23 : a 2 < a 3 := hmono (by decide)
  have h34 : a 3 < a 4 := hmono (by decide)
  have h45 : a 4 < a 5 := hmono (by decide)
  have h56 : a 5 < a 6 := hmono (by decide)
  have h67 : a 6 < a 7 := hmono (by decide)
  have h78 : a 7 < a 8 := hmono (by decide)
  have ha1_ge4 : 4 ≤ a 1 := by
    have hf1 := hforb 1
    simp only [isForbB, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf1
    omega
  obtain ⟨hb6, hb4, hb2, -, -, hlin1, hlin2, hlin3⟩ := sidon9_linear_bounds hmono hS ha0
  rw [ha0, Nat.sub_zero, ha8] at hlin1 hlin2 hlin3
  have hcb := dgr9_certB_args ha1_ge4 (ha8 ▸ h78) (by simpa [Nat.add_assoc] using hlin1)
  have h2 : checkBForG1g8 (a 1) (45 - a 7) = true :=
    certB_all hcb.1 hcb.2.1 hcb.2.2
  have h2_if1 : ¬ (45 ≤ 45 - a 7 + a 1) :=
    dgr9_not_le_sub_add (hmono (by decide : (1 : Fin 9) < 7)) (ha8 ▸ h78)
  have ha7_eq : 45 - (45 - a 7) = a 7 := Nat.sub_sub_self (le_of_lt (ha8 ▸ h78))
  have ha7_le45 : a 7 ≤ 45 := le_of_lt (ha8 ▸ h78)
  have h71_notlt : ¬ (a 7 - a 1 < 21) := Nat.not_lt.mpr hb6
  have hg2_lo : 1 ≤ a 2 - a 1 := Nat.sub_pos_of_lt h12
  have hg7_lo : 1 ≤ a 7 - a 6 := Nat.sub_pos_of_lt h67
  have h2_if3 : ¬ (39 < 3 * (a 1 + (45 - a 7)) + 2) :=
    dgr9_not_lt_add3 (A := 270) (B := 231) hlin2 hg2_lo hg7_lo
  have hg2_hi : a 2 - a 1 ≤ 39 - 3 * (a 1 + (45 - a 7)) - 1 :=
    dgr9_le_sub4_1 (A := 270) (B := 231) (C1 := 3 * (a 1 + (45 - a 7))) (C2 := 0)
      (by simpa using hlin2) hg7_lo
  have ha2_eq : a 1 + (a 2 - a 1) = a 2 := Nat.add_sub_of_le (le_of_lt h12)
  have h72_notle : ¬ (a 7 ≤ a 2) := Nat.not_le.mpr (hmono (by decide : (2 : Fin 9) < 7))
  have hg7_hi : a 7 - a 6 ≤ 39 - 3 * (a 1 + (45 - a 7)) - (a 2 - a 1) :=
    dgr9_le_sub3 (A := 270) (B := 231) hlin2
  have ha6_eq : a 7 - (a 7 - a 6) = a 6 := Nat.sub_sub_self (le_of_lt h67)
  have h4_if1_lt : ¬ (a 7 ≤ a 7 - a 6 + a 2) :=
    dgr9_not_le_sub_add (hmono (by decide : (2 : Fin 9) < 6)) h67
  have h62_notlt : ¬ (a 6 - a 2 < 10) := Nat.not_lt.mpr hb4
  have hg3_lo : 1 ≤ a 3 - a 2 := Nat.sub_pos_of_lt h23
  have hg6_lo : 1 ≤ a 6 - a 5 := Nat.sub_pos_of_lt h56
  have h4_if3 : ¬ (99 < 6 * (a 1 + (45 - a 7)) + 3 * ((a 2 - a 1) + (a 7 - a 6)) + 2) :=
    dgr9_not_lt_add4 (A := 450) (B := 351) hlin3 hg3_lo hg6_lo
  have hg3_hi : a 3 - a 2 ≤ 99 - 6 * (a 1 + (45 - a 7)) -
      3 * ((a 2 - a 1) + (a 7 - a 6)) - 1 :=
    dgr9_le_sub4_1 (A := 450) (B := 351) hlin3 hg6_lo
  have ha3_eq : a 2 + (a 3 - a 2) = a 3 := Nat.add_sub_of_le (le_of_lt h23)
  have h63_notle : ¬ (a 6 ≤ a 3) := Nat.not_le.mpr (hmono (by decide : (3 : Fin 9) < 6))
  have hg6_hi : a 6 - a 5 ≤ 99 - 6 * (a 1 + (45 - a 7)) -
      3 * ((a 2 - a 1) + (a 7 - a 6)) - (a 3 - a 2) :=
    dgr9_le_sub4_2 (A := 450) (B := 351) hlin3
  have ha5_eq : a 6 - (a 6 - a 5) = a 5 := Nat.sub_sub_self (le_of_lt h56)
  have h6_if1_lt : ¬ (a 6 ≤ a 6 - a 5 + a 3) :=
    dgr9_not_le_sub_add (hmono (by decide : (3 : Fin 9) < 5)) h56
  have h53_notlt : ¬ (a 5 - a 3 < 3) := Nat.not_lt.mpr hb2
  have ha4_lo : a 3 + 1 ≤ a 4 := h34
  have ha4_hi : a 4 ≤ a 5 - 1 := Nat.le_sub_one_of_lt h45
  have hne78 : a 7 ≠ a 8 := ne_of_lt h78
  have hne21 : a 2 ≠ a 1 := ne_of_gt h12
  have hne67 : a 6 ≠ a 7 := ne_of_lt h67
  have hne32 : a 3 ≠ a 2 := ne_of_gt h23
  have hne56 : a 5 ≠ a 6 := ne_of_lt h56
  have hne43 : a 4 ≠ a 3 := ne_of_gt h34
  have hne45 : a 4 ≠ a 5 := ne_of_lt h45
  have hne_ij : ∀ {i j : Fin 9}, i ≠ j → a i ≠ a j := fun hij h => hij (hmono.injective h)
  have hm0_nd : ([0, 45] : List ℕ).Nodup := by decide
  have ha1_not : a 1 ∉ ([0, 45] : List ℕ) := by
    simp [← ha0, ← ha8, hne_ij (by decide : (1 : Fin 9) ≠ 0), hne_ij (by decide : (1 : Fin 9) ≠ 8)]
  have hm1_nd : (a 1 :: [0, 45]).Nodup := List.nodup_cons.2 ⟨ha1_not, hm0_nd⟩
  have ha7_not : a 7 ∉ a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (7 : Fin 9) ≠ 1), hne_ij (by decide : (7 : Fin 9) ≠ 0),
      hne_ij (by decide : (7 : Fin 9) ≠ 8)]
  have hm2_nd : (a 7 :: a 1 :: [0, 45]).Nodup := List.nodup_cons.2 ⟨ha7_not, hm1_nd⟩
  have ha2_not : a 2 ∉ a 7 :: a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (2 : Fin 9) ≠ 7), hne_ij (by decide : (2 : Fin 9) ≠ 1),
      hne_ij (by decide : (2 : Fin 9) ≠ 0), hne_ij (by decide : (2 : Fin 9) ≠ 8)]
  have hm3_nd : (a 2 :: a 7 :: a 1 :: [0, 45]).Nodup := List.nodup_cons.2 ⟨ha2_not, hm2_nd⟩
  have ha6_not : a 6 ∉ a 2 :: a 7 :: a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (6 : Fin 9) ≠ 2), hne_ij (by decide : (6 : Fin 9) ≠ 7),
      hne_ij (by decide : (6 : Fin 9) ≠ 1), hne_ij (by decide : (6 : Fin 9) ≠ 0),
      hne_ij (by decide : (6 : Fin 9) ≠ 8)]
  have hm4_nd : (a 6 :: a 2 :: a 7 :: a 1 :: [0, 45]).Nodup := List.nodup_cons.2 ⟨ha6_not, hm3_nd⟩
  have ha3_not : a 3 ∉ a 6 :: a 2 :: a 7 :: a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (3 : Fin 9) ≠ 6), hne_ij (by decide : (3 : Fin 9) ≠ 2),
      hne_ij (by decide : (3 : Fin 9) ≠ 7), hne_ij (by decide : (3 : Fin 9) ≠ 1),
      hne_ij (by decide : (3 : Fin 9) ≠ 0), hne_ij (by decide : (3 : Fin 9) ≠ 8)]
  have hm5_nd : (a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45]).Nodup :=
    List.nodup_cons.2 ⟨ha3_not, hm4_nd⟩
  have ha5_not : a 5 ∉ a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (5 : Fin 9) ≠ 3), hne_ij (by decide : (5 : Fin 9) ≠ 6),
      hne_ij (by decide : (5 : Fin 9) ≠ 2), hne_ij (by decide : (5 : Fin 9) ≠ 7),
      hne_ij (by decide : (5 : Fin 9) ≠ 1), hne_ij (by decide : (5 : Fin 9) ≠ 0),
      hne_ij (by decide : (5 : Fin 9) ≠ 8)]
  have hm6_nd : (a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45]).Nodup :=
    List.nodup_cons.2 ⟨ha5_not, hm5_nd⟩
  have ha4_not : a 4 ∉ a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45] := by
    simp [← ha0, ← ha8, hne_ij (by decide : (4 : Fin 9) ≠ 5), hne_ij (by decide : (4 : Fin 9) ≠ 3),
      hne_ij (by decide : (4 : Fin 9) ≠ 6), hne_ij (by decide : (4 : Fin 9) ≠ 2),
      hne_ij (by decide : (4 : Fin 9) ≠ 7), hne_ij (by decide : (4 : Fin 9) ≠ 1),
      hne_ij (by decide : (4 : Fin 9) ≠ 0), hne_ij (by decide : (4 : Fin 9) ≠ 8)]
  have hm0_sub : ∀ m ∈ ([0, 45] : List ℕ), m ∈ Set.range a := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨0, ha0⟩
    · exact ⟨8, ha8⟩
  have hm1_sub : ∀ m ∈ a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨1, rfl⟩; exact hm0_sub m hm
  have hm2_sub : ∀ m ∈ a 7 :: a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨7, rfl⟩; exact hm1_sub m hm
  have hm3_sub : ∀ m ∈ a 2 :: a 7 :: a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨2, rfl⟩; exact hm2_sub m hm
  have hm4_sub : ∀ m ∈ a 6 :: a 2 :: a 7 :: a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨6, rfl⟩; exact hm3_sub m hm
  have hm5_sub : ∀ m ∈ a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨3, rfl⟩; exact hm4_sub m hm
  have hm6_sub : ∀ m ∈ a 5 :: a 3 :: a 6 :: a 2 :: a 7 :: a 1 :: [0, 45], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨5, rfl⟩; exact hm5_sub m hm
  have hu0 : MaskExact [0, 45] (2 ^ 45) := maskExact_pair (by decide)
  unfold checkBForG1g8 at h2
  dsimp only at h2
  simp only [hforb 1, Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨u1, hadd1, hu1⟩ := addMark_sound hS hm0_nd hm0_sub ⟨1, rfl⟩ ha1_not hu0
  rw [hadd1] at h2
  dsimp only at h2
  have hb_g8 : hasBit u1 (45 - a 7) = false := by
    have h := hasBit_false_of_fresh hS hm1_sub hu1 ⟨7, rfl⟩ ⟨8, rfl⟩ hne78 ha7_not
    rw [ha8] at h
    rwa [absDiff_eq_sub ha7_le45] at h
  have h2_if2 : (isForbB (a 7) || a 7 - a 1 < 21 || hasBit u1 (45 - a 7)) = false := by
    rw [hforb 7, hb_g8, Bool.false_or, Bool.or_false]; exact decide_eq_false h71_notlt
  simp only [h2_if1, ↓reduceIte, ha7_eq, h2_if2, Bool.false_eq_true] at h2
  obtain ⟨u2, hadd2, hu2⟩ := addMark_sound hS hm1_nd hm1_sub ⟨7, rfl⟩ ha7_not hu1
  rw [hadd2] at h2
  dsimp only at h2
  simp only [h2_if3, ↓reduceIte] at h2
  have h3 := allRange_eq_true h2 (x := a 2 - a 1) hg2_lo hg2_hi
  have hb_g2 : hasBit u2 (a 2 - a 1) = false := by
    have h := hasBit_false_of_fresh hS hm2_sub hu2 ⟨2, rfl⟩ ⟨1, rfl⟩ hne21 ha2_not
    rwa [absDiff_comm, absDiff_eq_sub h12.le] at h
  have h3_if : (a 7 ≤ a 2 || isForbB (a 2) || hasBit u2 (a 2 - a 1)) = false := by
    rw [hforb 2, hb_g2, Bool.or_false, Bool.or_false]; exact decide_eq_false h72_notle
  simp only [ha2_eq, h3_if, Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨u3, hadd3, hu3⟩ := addMark_sound hS hm2_nd hm2_sub ⟨2, rfl⟩ ha2_not hu2
  rw [hadd3] at h3
  dsimp only at h3
  have h4 := allRange_eq_true h3 (x := a 7 - a 6) hg7_lo hg7_hi
  have hb_g7 : hasBit u3 (a 7 - a 6) = false := by
    have h := hasBit_false_of_fresh hS hm3_sub hu3 ⟨6, rfl⟩ ⟨7, rfl⟩ hne67 ha6_not
    rwa [absDiff_eq_sub h67.le] at h
  have h4_if1 : (a 7 ≤ a 7 - a 6 + a 2 || hasBit u3 (a 7 - a 6)) = false := by
    rw [hb_g7, Bool.or_false]; exact decide_eq_false h4_if1_lt
  have h4_if2 : (isForbB (a 6) || a 6 - a 2 < 10) = false := by
    rw [hforb 6, Bool.false_or]; exact decide_eq_false h62_notlt
  simp only [h4_if1, Bool.false_eq_true, ↓reduceIte, ha6_eq, h4_if2] at h4
  obtain ⟨u4, hadd4, hu4⟩ := addMark_sound hS hm3_nd hm3_sub ⟨6, rfl⟩ ha6_not hu3
  rw [hadd4] at h4
  dsimp only at h4
  simp only [h4_if3, ↓reduceIte] at h4
  have h5 := allRange_eq_true h4 (x := a 3 - a 2) hg3_lo hg3_hi
  have hb_g3 : hasBit u4 (a 3 - a 2) = false := by
    have h := hasBit_false_of_fresh hS hm4_sub hu4 ⟨3, rfl⟩ ⟨2, rfl⟩ hne32 ha3_not
    rwa [absDiff_comm, absDiff_eq_sub h23.le] at h
  have h5_if : (a 6 ≤ a 3 || isForbB (a 3) || hasBit u4 (a 3 - a 2)) = false := by
    rw [hforb 3, hb_g3, Bool.or_false, Bool.or_false]; exact decide_eq_false h63_notle
  simp only [ha3_eq, h5_if, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨u5, hadd5, hu5⟩ := addMark_sound hS hm4_nd hm4_sub ⟨3, rfl⟩ ha3_not hu4
  rw [hadd5] at h5
  dsimp only at h5
  have h6 := allRange_eq_true h5 (x := a 6 - a 5) hg6_lo hg6_hi
  have hb_g6 : hasBit u5 (a 6 - a 5) = false := by
    have h := hasBit_false_of_fresh hS hm5_sub hu5 ⟨5, rfl⟩ ⟨6, rfl⟩ hne56 ha5_not
    rwa [absDiff_eq_sub h56.le] at h
  have h6_if1 : (a 6 ≤ a 6 - a 5 + a 3 || hasBit u5 (a 6 - a 5)) = false := by
    rw [hb_g6, Bool.or_false]; exact decide_eq_false h6_if1_lt
  have h6_if2 : (isForbB (a 5) || a 5 - a 3 < 3) = false := by
    rw [hforb 5, Bool.false_or]; exact decide_eq_false h53_notlt
  simp only [h6_if1, Bool.false_eq_true, ↓reduceIte, ha5_eq, h6_if2] at h6
  obtain ⟨u6, hadd6, hu6⟩ := addMark_sound hS hm5_nd hm5_sub ⟨5, rfl⟩ ha5_not hu5
  rw [hadd6] at h6
  dsimp only at h6
  have h7 := allRange_eq_true h6 (x := a 4) ha4_lo ha4_hi
  have hb_g4 : hasBit u6 (a 4 - a 3) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨3, rfl⟩ hne43 ha4_not
    rwa [absDiff_comm, absDiff_eq_sub h34.le] at h
  have hb_g5 : hasBit u6 (a 5 - a 4) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨5, rfl⟩ hne45 ha4_not
    rwa [absDiff_eq_sub h45.le] at h
  simp only [hforb 4, hb_g4, hb_g5, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h7
  obtain ⟨u7, hadd7, -⟩ := addMark_sound hS hm6_nd hm6_sub ⟨4, rfl⟩ ha4_not hu6
  rw [hadd7] at h7
  exact Bool.false_ne_true h7

/-- Complete classification of 9-mark Golomb rulers in `{0, ..., 44}`: only `ruler0A` and
its reflection `ruler0B` exist. -/
theorem classify_sidon9_Icc0_44 {s : Finset ℕ} (hsub : s ⊆ Icc 0 44) (hcard : s.card = 9)
    (hS : IsSidon (s : Set ℕ)) : s = ruler0A ∨ s = ruler0B := by
  let e := s.orderEmbOfFin hcard
  have hrange : Set.range e = (s : Set ℕ) := range_orderEmbOfFin s hcard
  have he_le : ∀ i : Fin 9, e i ≤ 44 := fun i =>
    (mem_Icc.1 (hsub (orderEmbOfFin_mem s hcard i))).2
  have he_ge0 : ∀ i : Fin 9, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 9 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij
    have h2 := he_ge0 i
    dsimp only [b]
    omega
  have hb_range : Set.range b = (fun x => x - e 0) '' (s : Set ℕ) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, ← hrange]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hS ?_
    intro x hx
    rw [← hrange] at hx
    obtain ⟨i, rfl⟩ := hx
    exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  have hb8 : b 8 ≤ 44 := by
    have := he_le 8
    dsimp only [b]
    omega
  have hneq_gaps : b 1 ≠ b 8 - b 7 := by
    intro heq
    have h78 := hb_mono (show (7 : Fin 9) < 8 by decide)
    have h01 := hb_mono (show (0 : Fin 9) < 1 by decide)
    have h17 := hb_mono (show (1 : Fin 9) < 7 by decide)
    have hsum : b 1 + b 7 = b 0 + b 8 := by omega
    rcases hb_sidon (b 1) ⟨1, rfl⟩ (b 0) ⟨0, rfl⟩ (b 7) ⟨7, rfl⟩ (b 8) ⟨8, rfl⟩ hsum with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  rcases lt_or_gt_of_ne hneq_gaps with hlt | hgt
  · left
    obtain ⟨hb8_eq, h1, h2, h3, h4, h5, h6, h7⟩ := factA_seq hb_mono hb_sidon hb0 hb8 hlt
    have he0 : e 0 = 0 := by
      have := he_le 8
      dsimp only [b] at hb8_eq
      omega
    have he_eq : ∀ i : Fin 9, e i = b i := fun i => by simp [b, he0]
    ext x
    rw [← mem_coe, ← hrange]
    simp only [Set.mem_range, ruler0A, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rw [he_eq i]
      fin_cases i <;> simp [hb0, h1, h2, h3, h4, h5, h6, h7, hb8_eq]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by rw [he_eq 0, hb0]⟩
      · exact ⟨1, by rw [he_eq 1, h1]⟩
      · exact ⟨2, by rw [he_eq 2, h2]⟩
      · exact ⟨3, by rw [he_eq 3, h3]⟩
      · exact ⟨4, by rw [he_eq 4, h4]⟩
      · exact ⟨5, by rw [he_eq 5, h5]⟩
      · exact ⟨6, by rw [he_eq 6, h6]⟩
      · exact ⟨7, by rw [he_eq 7, h7]⟩
      · exact ⟨8, by rw [he_eq 8, hb8_eq]⟩
  · right
    let c : Fin 9 → ℕ := fun i => b 8 - b i.rev
    have hc_mono : StrictMono c := fun i j hij => by
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.2 hij
      have h1 := hb_mono hrev
      have h2 := hb_mono.monotone (show i.rev ≤ 8 by omega)
      dsimp only [c]
      omega
    have hc_range : Set.range c = (fun x => b 8 - x) '' Set.range b := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨b i.rev, ⟨i.rev, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i.rev, by simp [c]⟩
    have hc_sidon : IsSidon (Set.range c) := by
      rw [hc_range]
      refine isSidon_reflect hb_sidon ?_
      rintro _ ⟨i, rfl⟩
      exact hb_mono.monotone (show i ≤ 8 by omega)
    have hc0 : c 0 = 0 := by simp [c]
    have hc8 : c 8 ≤ 44 := by simp [c, hb0]; exact hb8
    have hcsym : c 1 < c 8 - c 7 := by
      have h1 : c 1 = b 8 - b 7 := rfl
      have h7 : c 7 = b 8 - b 1 := rfl
      have h8 : c 8 = b 8 := by simp [c, hb0]
      have h18 := hb_mono (show (1 : Fin 9) < 8 by decide)
      omega
    obtain ⟨hc8_eq, h1, h2, h3, h4, h5, h6, h7⟩ := factA_seq hc_mono hc_sidon hc0 hc8 hcsym
    have hb8_eq : b 8 = 44 := by simpa [c, hb0] using hc8_eq
    have he0 : e 0 = 0 := by
      have := he_le 8
      dsimp only [b] at hb8_eq
      omega
    have he_eq : ∀ i : Fin 9, e i = b i := fun i => by simp [b, he0]
    have hb_le : ∀ i : Fin 9, b i ≤ 44 := fun i => by
      rw [← hb8_eq]; exact hb_mono.monotone (show i ≤ 8 by omega)
    have hb_vals :
        b 0 = 0 ∧ b 1 = 3 ∧ b 2 = 9 ∧ b 3 = 17 ∧ b 4 = 19 ∧
        b 5 = 32 ∧ b 6 = 39 ∧ b 7 = 43 ∧ b 8 = 44 := by
      have h7' : 44 - b 1 = 41 := by simpa [c, hb8_eq] using h7
      have h6' : 44 - b 2 = 35 := by simpa [c, hb8_eq] using h6
      have h5' : 44 - b 3 = 27 := by simpa [c, hb8_eq] using h5
      have h4' : 44 - b 4 = 25 := by simpa [c, hb8_eq] using h4
      have h3' : 44 - b 5 = 12 := by simpa [c, hb8_eq] using h3
      have h2' : 44 - b 6 = 5 := by simpa [c, hb8_eq] using h2
      have h1' : 44 - b 7 = 1 := by simpa [c, hb8_eq] using h1
      have := hb_le 1; have := hb_le 2; have := hb_le 3; have := hb_le 4
      have := hb_le 5; have := hb_le 6; have := hb_le 7
      omega
    ext x
    rw [← mem_coe, ← hrange]
    simp only [Set.mem_range, ruler0B, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rw [he_eq i]
      fin_cases i <;> simp [hb_vals]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by rw [he_eq 0, hb_vals.1]⟩
      · exact ⟨1, by rw [he_eq 1, hb_vals.2.1]⟩
      · exact ⟨2, by rw [he_eq 2, hb_vals.2.2.1]⟩
      · exact ⟨3, by rw [he_eq 3, hb_vals.2.2.2.1]⟩
      · exact ⟨4, by rw [he_eq 4, hb_vals.2.2.2.2.1]⟩
      · exact ⟨5, by rw [he_eq 5, hb_vals.2.2.2.2.2.1]⟩
      · exact ⟨6, by rw [he_eq 6, hb_vals.2.2.2.2.2.2.1]⟩
      · exact ⟨7, by rw [he_eq 7, hb_vals.2.2.2.2.2.2.2.1]⟩
      · exact ⟨8, by rw [he_eq 8, hb_vals.2.2.2.2.2.2.2.2]⟩

lemma classify_sidon9_shift {k : ℕ} {r : Finset ℕ} (hsub : r ⊆ Icc k (k + 44))
    (hcard : r.card = 9) (hS : IsSidon (r : Set ℕ)) :
    r = ruler0A.image (· + k) ∨ r = ruler0B.image (· + k) := by
  let s := r.image (· - k)
  have hge : ∀ x ∈ r, k ≤ x := fun x hx => (mem_Icc.1 (hsub hx)).1
  have hinj : Set.InjOn (· - k) (r : Set ℕ) := by
    intro a ha b hb h
    dsimp only at h
    have := hge a ha; have := hge b hb
    omega
  have hs_sub : s ⊆ Icc 0 44 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have h := mem_Icc.1 (hsub hx)
    exact mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
  have hs_card : s.card = 9 := by rw [card_image_of_injOn hinj, hcard]
  have hs_sidon : IsSidon (s : Set ℕ) := by
    rw [coe_image]
    exact isSidon_sub_const hS hge
  have hrec : s.image (· + k) = r := by
    ext x
    simp only [s, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have := hge y hy
      rwa [Nat.sub_add_cancel this]
    · intro hx
      exact ⟨x - k, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hge x hx)⟩
  rcases classify_sidon9_Icc0_44 hs_sub hs_card hs_sidon with h | h
  · left; rw [← hrec, h]
  · right; rw [← hrec, h]

/-- Exact value `H(1, 9) = 45` (optimality of the length-44 9-mark Golomb ruler). -/
theorem isLeastDGRScope_one_nine : IsLeastDGRScope 1 9 45 := by
  have hS : IsSidon (([1, 2, 6, 13, 26, 28, 36, 42, 45] : List ℕ).toFinset : Set ℕ) :=
    isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hEq : ([1, 2, 6, 13, 26, 28, 36, 42, 45] : List ℕ).toFinset =
      ({1, 2, 6, 13, 26, 28, 36, 42, 45} : Finset ℕ) := by decide
  rw [hEq] at hS
  refine ⟨by omega, ⟨{{1, 2, 6, 13, 26, 28, 36, 42, 45}}, by decide, ?_, by decide⟩, ?_⟩
  · intro r hr
    simp only [mem_singleton] at hr
    subst hr
    refine ⟨?_, by decide, hS⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_Icc]; omega
  intro M hMpos hMlt ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hS'⟩ := hRmem r (by simp)
  have hsub45 : r ⊆ Icc 1 (1 + 44) := fun x hx => by
    have := mem_Icc.1 (hsub hx)
    exact mem_Icc.2 ⟨this.1, by omega⟩
  have h45_not : 45 ∉ r := fun h => by
    have := (mem_Icc.1 (hsub h)).2
    omega
  rcases classify_sidon9_shift hsub45 hcard hS' with h | h
  · have h45 : 45 ∈ ruler0A.image (· + 1) := by decide
    exact h45_not (h ▸ h45)
  · have h45 : 45 ∈ ruler0B.image (· + 1) := by decide
    exact h45_not (h ▸ h45)

/-- Explicit witness that `[1, 46]` contains two disjoint 9-mark Golomb rulers (`H(2, 9) ≤ 46`). -/
theorem hasDGRIn_two_nine_Icc46 : HasDGRIn 2 9 (Icc 1 46) := by
  have hS1 : IsSidon (([1, 4, 10, 18, 20, 33, 40, 44, 45] : List ℕ).toFinset : Set ℕ) :=
    isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hS2 : IsSidon (([2, 3, 7, 14, 27, 29, 37, 43, 46] : List ℕ).toFinset : Set ℕ) :=
    isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hEq1 : ([1, 4, 10, 18, 20, 33, 40, 44, 45] : List ℕ).toFinset =
      ({1, 4, 10, 18, 20, 33, 40, 44, 45} : Finset ℕ) := by decide
  have hEq2 : ([2, 3, 7, 14, 27, 29, 37, 43, 46] : List ℕ).toFinset =
      ({2, 3, 7, 14, 27, 29, 37, 43, 46} : Finset ℕ) := by decide
  rw [hEq1] at hS1
  rw [hEq2] at hS2
  refine ⟨{{1, 4, 10, 18, 20, 33, 40, 44, 45}, {2, 3, 7, 14, 27, 29, 37, 43, 46}},
    by decide, ?_, by decide⟩
  intro r hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · refine ⟨?_, by decide, hS1⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_Icc]; omega
  · refine ⟨?_, by decide, hS2⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_Icc]; omega

/-- The 46-element positive set `dgrA0 = [1, 47] \ {2}` contains no two disjoint 9-mark Golomb
rulers (`Y(2, 9) ≥ 47 > 46 ≥ H(2, 9)`). -/
theorem not_hasDGRIn_two_nine_dgrA0 : ¬ HasDGRIn 2 9 dgrA0 := by
  rintro ⟨R, hRcard, hRmem, hRdisj⟩
  obtain ⟨r₁, r₂, hne, rfl⟩ := card_eq_two.1 hRcard
  have hdisj : Disjoint r₁ r₂ := hRdisj r₁ (by simp) r₂ (by simp) hne
  suffices hmain : ∀ s₁ s₂ : Finset ℕ,
      s₁ ⊆ dgrA0 → s₁.card = 9 → IsSidon (s₁ : Set ℕ) →
      s₂ ⊆ dgrA0 → s₂.card = 9 → IsSidon (s₂ : Set ℕ) →
      Disjoint s₁ s₂ → 1 ∉ s₂ → False by
    by_cases h1 : 1 ∈ r₂
    · have h1' : 1 ∉ r₁ := fun h => (disjoint_left.1 hdisj h) h1
      exact hmain r₂ r₁
        (hRmem r₂ (by simp)).1 (hRmem r₂ (by simp)).2.1 (hRmem r₂ (by simp)).2.2
        (hRmem r₁ (by simp)).1 (hRmem r₁ (by simp)).2.1 (hRmem r₁ (by simp)).2.2
        hdisj.symm h1'
    · exact hmain r₁ r₂
        (hRmem r₁ (by simp)).1 (hRmem r₁ (by simp)).2.1 (hRmem r₁ (by simp)).2.2
        (hRmem r₂ (by simp)).1 (hRmem r₂ (by simp)).2.1 (hRmem r₂ (by simp)).2.2
        hdisj h1
  intro s₁ s₂ hs₁ hs₁c hs₁S hs₂ hs₂c hs₂S hdisj h1not
  have hs₂_sub : s₂ ⊆ Icc 3 (3 + 44) := by
    intro x hx
    have hx0 := hs₂ hx
    simp only [dgrA0, mem_erase, mem_Icc] at hx0
    have hx1 : x ≠ 1 := fun h => h1not (h ▸ hx)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hrA_eq : ruler0A.image (· + 3) = {3, 4, 8, 15, 28, 30, 38, 44, 47} := by decide
  have hrB_eq : ruler0B.image (· + 3) = {3, 6, 12, 20, 22, 35, 42, 46, 47} := by decide
  have hr1A_eq : ruler0A.image (· + 1) = {1, 2, 6, 13, 26, 28, 36, 42, 45} := by decide
  have hr1B_eq : ruler0B.image (· + 1) = {1, 4, 10, 18, 20, 33, 40, 44, 45} := by decide
  have no_in_1_45 : s₁ ⊆ Icc 1 (1 + 44) → (4 ∈ s₂ ∨ 20 ∈ s₂) → False := by
    intro hsub h420
    rcases classify_sidon9_shift hsub hs₁c hs₁S with h | h
    · rw [hr1A_eq] at h
      have h2 : 2 ∈ s₁ := by rw [h]; decide
      have h2' := hs₁ h2
      simp [dgrA0] at h2'
    · rw [hr1B_eq] at h
      rcases h420 with h4 | h20
      · exact disjoint_left.1 hdisj (by rw [h]; decide) h4
      · exact disjoint_left.1 hdisj (by rw [h]; decide) h20
  rcases classify_sidon9_shift hs₂_sub hs₂c hs₂S with hs₂_eq | hs₂_eq
  · rw [hrA_eq] at hs₂_eq
    have h47_not : 47 ∉ s₁ := fun h => disjoint_left.1 hdisj h (by rw [hs₂_eq]; decide)
    by_cases h46 : 46 ∈ s₁
    · by_cases h1 : 1 ∈ s₁
      · let e := s₁.orderEmbOfFin hs₁c
        have hrange : Set.range e = (s₁ : Set ℕ) := range_orderEmbOfFin s₁ hs₁c
        have he_bounds : ∀ i : Fin 9, 1 ≤ e i ∧ e i ≤ 46 := by
          intro i
          have hmem : e i ∈ s₁ := orderEmbOfFin_mem s₁ hs₁c i
          have h0 := hs₁ hmem
          simp only [dgrA0, mem_erase, mem_Icc] at h0
          have hne47 : e i ≠ 47 := fun h => h47_not (h ▸ hmem)
          omega
        have he0 : e 0 = 1 := by
          have h1mem : 1 ∈ Set.range e := by rw [hrange]; exact h1
          obtain ⟨i, hi⟩ := h1mem
          have hle := e.monotone (Fin.zero_le i)
          have hge := (he_bounds 0).1
          omega
        have he8 : e 8 = 46 := by
          have h46mem : 46 ∈ Set.range e := by rw [hrange]; exact h46
          obtain ⟨i, hi⟩ := h46mem
          have hle := e.monotone (show i ≤ 8 by omega)
          have hge := (he_bounds 8).2
          omega
        let a : Fin 9 → ℕ := fun i => e i - 1
        have ha_mono : StrictMono a := fun i j hij => by
          have h1 := e.strictMono hij
          have h2 := (he_bounds i).1
          dsimp only [a]
          omega
        have ha_range : Set.range a = (fun x => x - 1) '' (s₁ : Set ℕ) := by
          ext y
          simp only [Set.mem_range, Set.mem_image, ← hrange]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨e i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
        have ha_sidon : IsSidon (Set.range a) := by
          rw [ha_range]
          exact isSidon_sub_const hs₁S (fun x hx => (mem_Icc.1 (mem_of_mem_erase (hs₁ hx))).1)
        have ha_forb : ∀ i : Fin 9, isForbB (a i) = false := by
          intro i
          have hmem : e i ∈ s₁ := orderEmbOfFin_mem s₁ hs₁c i
          have h0 := hs₁ hmem
          simp only [dgrA0, mem_erase, mem_Icc] at h0
          have hnotA : e i ∉ ({3, 4, 8, 15, 28, 30, 38, 44, 47} : Finset ℕ) := by
            rw [← hs₂_eq]; exact disjoint_left.1 hdisj hmem
          simp only [mem_insert, mem_singleton, not_or] at hnotA
          have hge := (he_bounds i).1
          simp only [isForbB, a, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        exact factB_seq ha_mono ha_sidon (by simp [a, he0]) (by simp [a, he8]) ha_forb
      · have hs₁_sub : s₁ ⊆ Icc 3 (3 + 44) := by
          intro x hx
          have h0 := hs₁ hx
          simp only [dgrA0, mem_erase, mem_Icc] at h0
          have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
          exact mem_Icc.2 ⟨by omega, by omega⟩
        rcases classify_sidon9_shift hs₁_sub hs₁c hs₁S with h | h
        · rw [hrA_eq] at h
          exact disjoint_left.1 hdisj (by rw [h]; decide : (3 : ℕ) ∈ s₁) (by rw [hs₂_eq]; decide)
        · rw [hrB_eq] at h
          exact disjoint_left.1 hdisj (by rw [h]; decide : (3 : ℕ) ∈ s₁) (by rw [hs₂_eq]; decide)
    · have hs₁_sub : s₁ ⊆ Icc 1 (1 + 44) := by
        intro x hx
        have h0 := hs₁ hx
        simp only [dgrA0, mem_erase, mem_Icc] at h0
        have hx46 : x ≠ 46 := fun h => h46 (h ▸ hx)
        have hx47 : x ≠ 47 := fun h => h47_not (h ▸ hx)
        exact mem_Icc.2 ⟨by omega, by omega⟩
      exact no_in_1_45 hs₁_sub (Or.inl (by rw [hs₂_eq]; decide))
  · rw [hrB_eq] at hs₂_eq
    have h46_not : 46 ∉ s₁ := fun h => disjoint_left.1 hdisj h (by rw [hs₂_eq]; decide)
    have h47_not : 47 ∉ s₁ := fun h => disjoint_left.1 hdisj h (by rw [hs₂_eq]; decide)
    have hs₁_sub : s₁ ⊆ Icc 1 (1 + 44) := by
      intro x hx
      have h0 := hs₁ hx
      simp only [dgrA0, mem_erase, mem_Icc] at h0
      have hx46 : x ≠ 46 := fun h => h46_not (h ▸ hx)
      have hx47 : x ≠ 47 := fun h => h47_not (h ▸ hx)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    exact no_in_1_45 hs₁_sub (Or.inr (by rw [hs₂_eq]; decide))

lemma dgrA0_card : dgrA0.card = 46 := by
  rw [dgrA0, card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc]

lemma dgrA0_pos : ∀ a ∈ dgrA0, 0 < a := by
  intro a ha
  simp only [dgrA0, mem_erase, mem_Icc] at ha
  omega

/-- Explicit `(I, J) = (2, 9)` counterexample: `H(2, 9) ≤ 46`, and there is a positive set
`A ⊆ dgrA0` of size `H(2, 9)` admitting no pair of disjoint 9-mark Golomb rulers. -/
theorem counterexample_two_nine :
    ∃ N : ℕ, N ≤ 46 ∧ IsLeastDGRScope 2 9 N ∧
      ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = N ∧ ¬ HasDGRIn 2 9 A := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ HasDGRIn 2 9 (Icc 1 n) := ⟨46, by omega, hasDGRIn_two_nine_Icc46⟩
  let N := Nat.find hex
  have hN_spec : 0 < N ∧ HasDGRIn 2 9 (Icc 1 N) := Nat.find_spec hex
  have hN_le : N ≤ 46 := Nat.find_min' hex ⟨by omega, hasDGRIn_two_nine_Icc46⟩
  have hN_least : IsLeastDGRScope 2 9 N :=
    ⟨hN_spec.1, hN_spec.2, fun M hMpos hMlt =>
      fun hM => Nat.find_min hex hMlt ⟨hMpos, hM⟩⟩
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (s := dgrA0) (n := N) (dgrA0_card ▸ hN_le)
  have hApos : ∀ a ∈ A, 0 < a := fun a ha => dgrA0_pos a (hAsub ha)
  have hAno : ¬ HasDGRIn 2 9 A := fun hA => not_hasDGRIn_two_nine_dgrA0 (hasDGRIn_mono hAsub hA)
  exact ⟨N, hN_le, hN_least, A, hApos, hAcard, hAno⟩

/-- Exact value `H(2, 9) = 46`: `[1, 46]` contains two disjoint 9-mark Golomb rulers
(`hasDGRIn_two_nine_Icc46`), while every 9-mark Golomb ruler in `{1, ..., 45}` is a translate of
`ruler0A` or `ruler0B` by `1` (`classify_sidon9_shift`) and therefore contains `1`, so no two
disjoint 9-mark rulers fit in `{1, ..., M}` for `M < 46`. -/
theorem isLeastDGRScope_two_nine : IsLeastDGRScope 2 9 46 := by
  refine ⟨by omega, hasDGRIn_two_nine_Icc46, ?_⟩
  intro M _ hMlt hM
  obtain ⟨R, hRcard, hRmem, hRdisj⟩ :=
    hasDGRIn_mono (Icc_subset_Icc_right (by omega : M ≤ 45)) hM
  obtain ⟨s₁, s₂, hne, rfl⟩ := Finset.card_eq_two.1 hRcard
  obtain ⟨hs₁_sub, hs₁_card, hs₁_sidon⟩ := hRmem s₁ (by simp)
  obtain ⟨hs₂_sub, hs₂_card, hs₂_sidon⟩ := hRmem s₂ (by simp)
  have h1_mem : ∀ r : Finset ℕ, r ⊆ Icc 1 (1 + 44) → r.card = 9 → IsSidon (r : Set ℕ) → 1 ∈ r := by
    intro r hr_sub hr_card hr_sidon
    rcases classify_sidon9_shift hr_sub hr_card hr_sidon with rfl | rfl <;>
      exact mem_image.2 ⟨0, by decide, by omega⟩
  exact disjoint_left.1 (hRdisj s₁ (by simp) s₂ (by simp) hne)
    (h1_mem s₁ hs₁_sub hs₁_card hs₁_sidon)
    (h1_mem s₂ hs₂_sub hs₂_card hs₂_sidon)

/-- **Disproof of Conjecture 1 of Xiu–Fan–Liang (2014, arXiv:1405.4535) and
Xu–Xiu–Fan–Liang (2024, arXiv:2409.14409).**
It is false that for all positive integers `I, J`, every `H(I, J)`-element set of positive
integers contains `I` disjoint `J`-mark Golomb rulers. -/
theorem not_disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  intro h
  obtain ⟨N, ⟨-, -, hmin⟩, hall⟩ := h 2 9 (by omega) (by omega)
  have hNle : N ≤ 46 := by
    by_contra hlt
    exact hmin 46 (by omega) (by omega) hasDGRIn_two_nine_Icc46
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (s := dgrA0) (n := N) (dgrA0_card ▸ hNle)
  have hApos : ∀ a ∈ A, 0 < a := fun a ha => dgrA0_pos a (hAsub ha)
  exact not_hasDGRIn_two_nine_dgrA0 (hasDGRIn_mono hAsub (hall A hApos hAcard))

end DisjointGolombRulersRefutation
