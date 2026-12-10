/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Defs
public import DisjointGolombRulersRefutation.Core
public import DisjointGolombRulersRefutation.Certs.All110

/-!
# Pure-Kernel `(I = 1, J = 10)` Refutation (`DisjointGolombRulersRefutation.Refute110`)

Proves with zero `sorry`, zero `native_decide`, and standard axioms only:
* `isLeastDGRScope_one_ten`: exact value `H(1, 10) = 56` (optimality of the length-55
  10-mark Golomb ruler `{1, 2, 7, 11, 24, 27, 35, 42, 54, 56}`),
* `not_hasDGRIn_one_ten_dgrA1`: `¬ HasDGRIn 1 10 dgrA1` where
  `dgrA1 = {1, ..., 58} \ {3, 56}` has `56` positive integers (`Y(1, 10) ≥ 57 > 56 = H(1, 10)`),
* `counterexample_one_ten`: explicit refutation of Conjecture 1 even at `I = 1`.
-/

@[expose] public section

namespace DisjointGolombRulersRefutation

open Finset
open DisjointGolombRulersRefutation.Core
open DisjointGolombRulersRefutation.Certs

private lemma dgr10_not_le_sub_add {x y z : ℕ} (h1 : x < y) (h2 : y < z) :
    ¬ (z ≤ z - y + x) := by omega

private lemma dgr10_not_lt_add3 {A B C x y : ℕ} (h : B + C + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C + 2) := by omega

private lemma dgr10_not_lt_add3' {A B C x y : ℕ} (h : B + C + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A < B + C + 2) := by omega

private lemma dgr10_not_lt_add4 {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C1 + C2 + 2) := by omega

private lemma dgr10_not_lt_add4' {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A < B + C1 + C2 + 2) := by omega

private lemma dgr10_not_lt_add5 {A B C1 C2 C3 x y : ℕ} (h : B + C1 + C2 + C3 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C1 + C2 + C3 + 2) := by omega

private lemma dgr10_le_sub2 {A B D : ℕ} (h : B + D ≤ A) : D ≤ A - B := by omega

private lemma dgr10_le_sub3 {A B C D : ℕ} (h : B + C + D ≤ A) : D ≤ A - B - C := by omega

private lemma dgr10_le_sub4 {A B C1 C2 D : ℕ} (h : B + C1 + C2 + D ≤ A) :
    D ≤ A - B - C1 - C2 := by omega

private lemma dgr10_le_sub5 {A B C1 C2 C3 D : ℕ} (h : B + C1 + C2 + C3 + D ≤ A) :
    D ≤ A - B - C1 - C2 - C3 := by omega

/-- Generic soundness of `check10ForLg1g9g2`: if the outside-in checker returns `true` for
`(mode, a 9, a 1, a 9 - a 8, a 2 - a 1)`, then no strictly increasing 10-mark Sidon sequence
avoiding `isForb10 mode` with `a 0 = 0` exists. -/
lemma fact10_seq {mode : ℕ} {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0)
    (hforb : ∀ i : Fin 10, isForb10 mode (a i) = false)
    (hchk : check10ForLg1g9g2 mode (a 9) (a 1) (a 9 - a 8) (a 2 - a 1) = true) :
    False := by
  have h01 : a 0 < a 1 := hmono (by decide)
  have h12 : a 1 < a 2 := hmono (by decide)
  have h23 : a 2 < a 3 := hmono (by decide)
  have h34 : a 3 < a 4 := hmono (by decide)
  have h45 : a 4 < a 5 := hmono (by decide)
  have h56 : a 5 < a 6 := hmono (by decide)
  have h67 : a 6 < a 7 := hmono (by decide)
  have h78 : a 7 < a 8 := hmono (by decide)
  have h89 : a 8 < a 9 := hmono (by decide)
  obtain ⟨hb81, hb72, hb63, -, -, hlin2, hlin3, hlin4,
    hin8_12, hin8_123, hin8_1234, hin6_12, hin6_123⟩ := sidon10_linear_bounds hmono hS ha0
  rw [ha0, Nat.sub_zero] at hlin2 hlin3 hlin4
  set L := a 9
  have hLpos : 0 < L := lt_trans (ha0 ▸ h01) (hmono (by decide : (1 : Fin 10) < 9))
  have h2_if1 : ¬ (L ≤ L - a 8 + a 1) :=
    dgr10_not_le_sub_add (hmono (by decide : (1 : Fin 10) < 8)) h89
  have ha8_eq : L - (L - a 8) = a 8 := Nat.sub_sub_self (le_of_lt h89)
  have h81_notlt : ¬ (a 8 - a 1 < 31) := Nat.not_lt.mpr hb81
  have hg2_lo : 1 ≤ a 2 - a 1 := Nat.sub_pos_of_lt h12
  have hg8_lo : 1 ≤ a 8 - a 7 := Nat.sub_pos_of_lt h78
  have h2_if3 : ¬ (6 * L - 300 < 3 * (a 1 + (L - a 8)) + 2) :=
    dgr10_not_lt_add3 hlin2 hg2_lo hg8_lo
  have hrb2_ge : (a 2 - a 1) + (a 8 - a 7) ≤
      min (6 * L - 300 - 3 * (a 1 + (L - a 8))) (3 * (a 8 - a 1) - 91) :=
    le_min (dgr10_le_sub3 hlin2) (dgr10_le_sub2 hin8_12)
  have h2_if4 : ¬ (min (6 * L - 300 - 3 * (a 1 + (L - a 8))) (3 * (a 8 - a 1) - 91) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg2_lo hg8_lo) hrb2_ge)
  have ha2_eq : a 1 + (a 2 - a 1) = a 2 := Nat.add_sub_of_le (le_of_lt h12)
  have h82_notle : ¬ (a 8 ≤ a 2) := Nat.not_le.mpr (hmono (by decide : (2 : Fin 10) < 8))
  have ha7_eq : a 8 - (a 8 - a 7) = a 7 := Nat.sub_sub_self (le_of_lt h78)
  have h4_if1_lt : ¬ (a 8 ≤ a 8 - a 7 + a 2) :=
    dgr10_not_le_sub_add (hmono (by decide : (2 : Fin 10) < 7)) h78
  have h72_notlt : ¬ (a 7 - a 2 < 15) := Nat.not_lt.mpr hb72
  have hg3_lo : 1 ≤ a 3 - a 2 := Nat.sub_pos_of_lt h23
  have hg7_lo : 1 ≤ a 7 - a 6 := Nat.sub_pos_of_lt h67
  have h4_if3 :
      ¬ (10 * L - 465 < 6 * (a 1 + (L - a 8)) + 3 * ((a 2 - a 1) + (a 8 - a 7)) + 2) :=
    dgr10_not_lt_add4 hlin3 hg3_lo hg7_lo
  have h4_if4 :
      ¬ (6 * (a 8 - a 1) < 171 + 3 * ((a 2 - a 1) + (a 8 - a 7)) + 2) :=
    dgr10_not_lt_add3' hin8_123 hg3_lo hg7_lo
  have hrb3_ge : (a 3 - a 2) + (a 7 - a 6) ≤
      min (min (10 * L - 465 - 6 * (a 1 + (L - a 8)) - 3 * ((a 2 - a 1) + (a 8 - a 7)))
          (3 * (a 7 - a 2) - 45))
        (6 * (a 8 - a 1) - 171 - 3 * ((a 2 - a 1) + (a 8 - a 7))) :=
    le_min (le_min (dgr10_le_sub4 hlin3) (dgr10_le_sub2 hin6_12)) (dgr10_le_sub3 hin8_123)
  have h4_if5 :
      ¬ (min (min (10 * L - 465 - 6 * (a 1 + (L - a 8)) - 3 * ((a 2 - a 1) + (a 8 - a 7)))
          (3 * (a 7 - a 2) - 45))
        (6 * (a 8 - a 1) - 171 - 3 * ((a 2 - a 1) + (a 8 - a 7))) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg3_lo hg7_lo) hrb3_ge)
  have hg3_hi : (a 3 - a 2) + 1 ≤ (a 3 - a 2) + (a 7 - a 6) := Nat.add_le_add_left hg7_lo _
  have ha3_eq : a 2 + (a 3 - a 2) = a 3 := Nat.add_sub_of_le (le_of_lt h23)
  have h73_notle : ¬ (a 7 ≤ a 3) := Nat.not_le.mpr (hmono (by decide : (3 : Fin 10) < 7))
  have ha6_eq : a 7 - (a 7 - a 6) = a 6 := Nat.sub_sub_self (le_of_lt h67)
  have h6_if1_lt : ¬ (a 7 ≤ a 7 - a 6 + a 3) :=
    dgr10_not_le_sub_add (hmono (by decide : (3 : Fin 10) < 6)) h67
  have h63_notlt : ¬ (a 6 - a 3 < 6) := Nat.not_lt.mpr hb63
  have hg4_lo : 1 ≤ a 4 - a 3 := Nat.sub_pos_of_lt h34
  have hg6_lo : 1 ≤ a 6 - a 5 := Nat.sub_pos_of_lt h56
  have h6_if3 :
      ¬ (15 * L - 630 < 10 * (a 1 + (L - a 8)) + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
          3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add5 hlin4 hg4_lo hg6_lo
  have h6_if4 :
      ¬ (10 * (a 8 - a 1) < 253 + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
          3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add4' hin8_1234 hg4_lo hg6_lo
  have h6_if5 :
      ¬ (6 * (a 7 - a 2) < 78 + 3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add3' hin6_123 hg4_lo hg6_lo
  have hrb4_ge : (a 4 - a 3) + (a 6 - a 5) ≤
      min (min (15 * L - 630 - 10 * (a 1 + (L - a 8)) - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6)))
            (10 * (a 8 - a 1) - 253 - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6))))
          (6 * (a 7 - a 2) - 78 - 3 * ((a 3 - a 2) + (a 7 - a 6))) :=
    le_min (le_min (dgr10_le_sub5 hlin4) (dgr10_le_sub4 hin8_1234)) (dgr10_le_sub3 hin6_123)
  have h6_if6 :
      ¬ (min (min (15 * L - 630 - 10 * (a 1 + (L - a 8)) - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6)))
            (10 * (a 8 - a 1) - 253 - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6))))
          (6 * (a 7 - a 2) - 78 - 3 * ((a 3 - a 2) + (a 7 - a 6))) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg4_lo hg6_lo) hrb4_ge)
  have hg4_hi : (a 4 - a 3) + 1 ≤ (a 4 - a 3) + (a 6 - a 5) := Nat.add_le_add_left hg6_lo _
  have ha4_eq : a 3 + (a 4 - a 3) = a 4 := Nat.add_sub_of_le (le_of_lt h34)
  have h64_notle : ¬ (a 6 ≤ a 4) := Nat.not_le.mpr (hmono (by decide : (4 : Fin 10) < 6))
  have ha5_eq : a 6 - (a 6 - a 5) = a 5 := Nat.sub_sub_self (le_of_lt h56)
  have h8_if1_lt : ¬ (a 6 ≤ a 6 - a 5 + a 4) :=
    dgr10_not_le_sub_add (hmono (by decide : (4 : Fin 10) < 5)) h56
  -- Distinctness and list-membership facts (all proved cleanly before unfolding `hchk`).
  have hne89 : a 8 ≠ a 9 := ne_of_lt h89
  have hne21 : a 2 ≠ a 1 := ne_of_gt h12
  have hne78 : a 7 ≠ a 8 := ne_of_lt h78
  have hne32 : a 3 ≠ a 2 := ne_of_gt h23
  have hne67 : a 6 ≠ a 7 := ne_of_lt h67
  have hne43 : a 4 ≠ a 3 := ne_of_gt h34
  have hne56 : a 5 ≠ a 6 := ne_of_lt h56
  have hne54 : a 5 ≠ a 4 := ne_of_gt h45
  have hne_ij : ∀ {i j : Fin 10}, i ≠ j → a i ≠ a j := fun hij h => hij (hmono.injective h)
  have hm0_nd : ([0, L] : List ℕ).Nodup := by
    simp [ne_of_lt hLpos]
  have ha1_not : a 1 ∉ ([0, L] : List ℕ) := by
    simp [L, ← ha0, hne_ij (by decide : (1 : Fin 10) ≠ 0), hne_ij (by decide : (1 : Fin 10) ≠ 9)]
  have hm1_nd : (a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha1_not, hm0_nd⟩
  have ha8_not : a 8 ∉ a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (8 : Fin 10) ≠ 1), hne_ij (by decide : (8 : Fin 10) ≠ 0),
      hne_ij (by decide : (8 : Fin 10) ≠ 9)]
  have hm2_nd : (a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha8_not, hm1_nd⟩
  have ha2_not : a 2 ∉ a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (2 : Fin 10) ≠ 8), hne_ij (by decide : (2 : Fin 10) ≠ 1),
      hne_ij (by decide : (2 : Fin 10) ≠ 0), hne_ij (by decide : (2 : Fin 10) ≠ 9)]
  have hm3_nd : (a 2 :: a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha2_not, hm2_nd⟩
  have ha7_not : a 7 ∉ a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (7 : Fin 10) ≠ 2), hne_ij (by decide : (7 : Fin 10) ≠ 8),
      hne_ij (by decide : (7 : Fin 10) ≠ 1), hne_ij (by decide : (7 : Fin 10) ≠ 0),
      hne_ij (by decide : (7 : Fin 10) ≠ 9)]
  have hm4_nd : (a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha7_not, hm3_nd⟩
  have ha3_not : a 3 ∉ a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (3 : Fin 10) ≠ 7), hne_ij (by decide : (3 : Fin 10) ≠ 2),
      hne_ij (by decide : (3 : Fin 10) ≠ 8), hne_ij (by decide : (3 : Fin 10) ≠ 1),
      hne_ij (by decide : (3 : Fin 10) ≠ 0), hne_ij (by decide : (3 : Fin 10) ≠ 9)]
  have hm5_nd : (a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha3_not, hm4_nd⟩
  have ha6_not : a 6 ∉ a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (6 : Fin 10) ≠ 3), hne_ij (by decide : (6 : Fin 10) ≠ 7),
      hne_ij (by decide : (6 : Fin 10) ≠ 2), hne_ij (by decide : (6 : Fin 10) ≠ 8),
      hne_ij (by decide : (6 : Fin 10) ≠ 1), hne_ij (by decide : (6 : Fin 10) ≠ 0),
      hne_ij (by decide : (6 : Fin 10) ≠ 9)]
  have hm6_nd : (a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha6_not, hm5_nd⟩
  have ha4_not : a 4 ∉ a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (4 : Fin 10) ≠ 6), hne_ij (by decide : (4 : Fin 10) ≠ 3),
      hne_ij (by decide : (4 : Fin 10) ≠ 7), hne_ij (by decide : (4 : Fin 10) ≠ 2),
      hne_ij (by decide : (4 : Fin 10) ≠ 8), hne_ij (by decide : (4 : Fin 10) ≠ 1),
      hne_ij (by decide : (4 : Fin 10) ≠ 0), hne_ij (by decide : (4 : Fin 10) ≠ 9)]
  have hm7_nd : (a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha4_not, hm6_nd⟩
  have ha5_not : a 5 ∉ a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (5 : Fin 10) ≠ 4), hne_ij (by decide : (5 : Fin 10) ≠ 6),
      hne_ij (by decide : (5 : Fin 10) ≠ 3), hne_ij (by decide : (5 : Fin 10) ≠ 7),
      hne_ij (by decide : (5 : Fin 10) ≠ 2), hne_ij (by decide : (5 : Fin 10) ≠ 8),
      hne_ij (by decide : (5 : Fin 10) ≠ 1), hne_ij (by decide : (5 : Fin 10) ≠ 0),
      hne_ij (by decide : (5 : Fin 10) ≠ 9)]
  have hm0_sub : ∀ m ∈ ([0, L] : List ℕ), m ∈ Set.range a := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨0, ha0⟩
    · exact ⟨9, rfl⟩
  have hm1_sub : ∀ m ∈ a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨1, rfl⟩; exact hm0_sub m hm
  have hm2_sub : ∀ m ∈ a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨8, rfl⟩; exact hm1_sub m hm
  have hm3_sub : ∀ m ∈ a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨2, rfl⟩; exact hm2_sub m hm
  have hm4_sub : ∀ m ∈ a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨7, rfl⟩; exact hm3_sub m hm
  have hm5_sub : ∀ m ∈ a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨3, rfl⟩; exact hm4_sub m hm
  have hm6_sub : ∀ m ∈ a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨6, rfl⟩; exact hm5_sub m hm
  have hm7_sub : ∀ m ∈ a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨4, rfl⟩; exact hm6_sub m hm
  -- Now walk through `check10ForLg1g9g2` with ZERO `omega` calls.
  have hu0 : MaskExact [0, L] (2 ^ L) := maskExact_pair hLpos
  unfold check10ForLg1g9g2 at hchk
  dsimp only at hchk
  simp only [hforb 1, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨u1, hadd1, hu1⟩ := addMark_sound hS hm0_nd hm0_sub ⟨1, rfl⟩ ha1_not hu0
  rw [hadd1] at hchk
  dsimp only at hchk
  have hb_g9 : hasBit u1 (L - a 8) = false := by
    have h := hasBit_false_of_fresh hS hm1_sub hu1 ⟨8, rfl⟩ ⟨9, rfl⟩ hne89 ha8_not
    rwa [absDiff_eq_sub h89.le] at h
  have h2_if2 : (isForb10 mode (a 8) || a 8 - a 1 < 31 || hasBit u1 (L - a 8)) = false := by
    rw [hforb 8, hb_g9, Bool.false_or, Bool.or_false]; exact decide_eq_false h81_notlt
  simp only [h2_if1, ↓reduceIte, ha8_eq, h2_if2, Bool.false_eq_true] at hchk
  obtain ⟨u2, hadd2, hu2⟩ := addMark_sound hS hm1_nd hm1_sub ⟨8, rfl⟩ ha8_not hu1
  rw [hadd2] at hchk
  dsimp only at hchk
  simp only [h2_if3, h2_if4, ↓reduceIte] at hchk
  have hb_g2 : hasBit u2 (a 2 - a 1) = false := by
    have h := hasBit_false_of_fresh hS hm2_sub hu2 ⟨2, rfl⟩ ⟨1, rfl⟩ hne21 ha2_not
    rwa [absDiff_comm, absDiff_eq_sub h12.le] at h
  have h3_if : (a 8 ≤ a 2 || isForb10 mode (a 2) || hasBit u2 (a 2 - a 1)) = false := by
    rw [hforb 2, hb_g2, Bool.or_false, Bool.or_false]; exact decide_eq_false h82_notle
  simp only [ha2_eq, h3_if, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨u3, hadd3, hu3⟩ := addMark_sound hS hm2_nd hm2_sub ⟨2, rfl⟩ ha2_not hu2
  rw [hadd3] at hchk
  dsimp only at hchk
  -- Step 4: g8 = a 8 - a 7
  have h4 := allRange_eq_true hchk (x := a 8 - a 7) hg8_lo (Nat.le_sub_of_add_le' hrb2_ge)
  have hb_g8 : hasBit u3 (a 8 - a 7) = false := by
    have h := hasBit_false_of_fresh hS hm3_sub hu3 ⟨7, rfl⟩ ⟨8, rfl⟩ hne78 ha7_not
    rwa [absDiff_eq_sub h78.le] at h
  have h4_if1 : (a 8 ≤ a 8 - a 7 + a 2 || hasBit u3 (a 8 - a 7)) = false := by
    rw [hb_g8, Bool.or_false]; exact decide_eq_false h4_if1_lt
  have h4_if2 : (isForb10 mode (a 7) || a 7 - a 2 < 15) = false := by
    rw [hforb 7, Bool.false_or]; exact decide_eq_false h72_notlt
  simp only [h4_if1, Bool.false_eq_true, ↓reduceIte, ha7_eq, h4_if2] at h4
  obtain ⟨u4, hadd4, hu4⟩ := addMark_sound hS hm3_nd hm3_sub ⟨7, rfl⟩ ha7_not hu3
  rw [hadd4] at h4
  dsimp only at h4
  simp only [h4_if3, h4_if4, h4_if5, ↓reduceIte] at h4
  -- Step 5: g3 = a 3 - a 2
  have h5 := allRange_eq_true h4 (x := a 3 - a 2) hg3_lo
    (Nat.le_sub_of_add_le (le_trans hg3_hi hrb3_ge))
  have hb_g3 : hasBit u4 (a 3 - a 2) = false := by
    have h := hasBit_false_of_fresh hS hm4_sub hu4 ⟨3, rfl⟩ ⟨2, rfl⟩ hne32 ha3_not
    rwa [absDiff_comm, absDiff_eq_sub h23.le] at h
  have h5_if : (a 7 ≤ a 3 || isForb10 mode (a 3) || hasBit u4 (a 3 - a 2)) = false := by
    rw [hforb 3, hb_g3, Bool.or_false, Bool.or_false]; exact decide_eq_false h73_notle
  simp only [ha3_eq, h5_if, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨u5, hadd5, hu5⟩ := addMark_sound hS hm4_nd hm4_sub ⟨3, rfl⟩ ha3_not hu4
  rw [hadd5] at h5
  dsimp only at h5
  -- Step 6: g7 = a 7 - a 6
  have h6 := allRange_eq_true h5 (x := a 7 - a 6) hg7_lo (Nat.le_sub_of_add_le' hrb3_ge)
  have hb_g7 : hasBit u5 (a 7 - a 6) = false := by
    have h := hasBit_false_of_fresh hS hm5_sub hu5 ⟨6, rfl⟩ ⟨7, rfl⟩ hne67 ha6_not
    rwa [absDiff_eq_sub h67.le] at h
  have h6_if1 : (a 7 ≤ a 7 - a 6 + a 3 || hasBit u5 (a 7 - a 6)) = false := by
    rw [hb_g7, Bool.or_false]; exact decide_eq_false h6_if1_lt
  have h6_if2 : (isForb10 mode (a 6) || a 6 - a 3 < 6) = false := by
    rw [hforb 6, Bool.false_or]; exact decide_eq_false h63_notlt
  simp only [h6_if1, Bool.false_eq_true, ↓reduceIte, ha6_eq, h6_if2] at h6
  obtain ⟨u6, hadd6, hu6⟩ := addMark_sound hS hm5_nd hm5_sub ⟨6, rfl⟩ ha6_not hu5
  rw [hadd6] at h6
  dsimp only at h6
  simp only [h6_if3, h6_if4, h6_if5, h6_if6, ↓reduceIte] at h6
  -- Step 7: g4 = a 4 - a 3
  have h7 := allRange_eq_true h6 (x := a 4 - a 3) hg4_lo
    (Nat.le_sub_of_add_le (le_trans hg4_hi hrb4_ge))
  have hb_g4 : hasBit u6 (a 4 - a 3) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨3, rfl⟩ hne43 ha4_not
    rwa [absDiff_comm, absDiff_eq_sub h34.le] at h
  have h7_if : (a 6 ≤ a 4 || isForb10 mode (a 4) || hasBit u6 (a 4 - a 3)) = false := by
    rw [hforb 4, hb_g4, Bool.or_false, Bool.or_false]; exact decide_eq_false h64_notle
  simp only [ha4_eq, h7_if, Bool.false_eq_true, ↓reduceIte] at h7
  obtain ⟨u7, hadd7, hu7⟩ := addMark_sound hS hm6_nd hm6_sub ⟨4, rfl⟩ ha4_not hu6
  rw [hadd7] at h7
  dsimp only at h7
  -- Step 8: g6 = a 6 - a 5
  have h8 := allRange_eq_true h7 (x := a 6 - a 5) hg6_lo (Nat.le_sub_of_add_le' hrb4_ge)
  have hb_g6 : hasBit u7 (a 6 - a 5) = false := by
    have h := hasBit_false_of_fresh hS hm7_sub hu7 ⟨5, rfl⟩ ⟨6, rfl⟩ hne56 ha5_not
    rwa [absDiff_eq_sub h56.le] at h
  have h8_if1 : (a 6 ≤ a 6 - a 5 + a 4 || hasBit u7 (a 6 - a 5)) = false := by
    rw [hb_g6, Bool.or_false]; exact decide_eq_false h8_if1_lt
  have hb_g5 : hasBit u7 (a 5 - a 4) = false := by
    have h := hasBit_false_of_fresh hS hm7_sub hu7 ⟨5, rfl⟩ ⟨4, rfl⟩ hne54 ha5_not
    rwa [absDiff_comm, absDiff_eq_sub h45.le] at h
  have h8_if2 : (isForb10 mode (a 5) || hasBit u7 (a 5 - a 4)) = false := by
    rw [hforb 5, hb_g5, Bool.false_or]
  simp only [h8_if1, Bool.false_eq_true, ↓reduceIte, ha5_eq, h8_if2] at h8
  obtain ⟨u8, hadd8, -⟩ := addMark_sound hS hm7_nd hm7_sub ⟨5, rfl⟩ ha5_not hu7
  rw [hadd8] at h8
  exact Bool.false_ne_true h8

/-- Reflection of a 10-mark sequence `a` with `a 0 = 0`. -/
def reflect10 (a : Fin 10 → ℕ) (i : Fin 10) : ℕ := a 9 - a i.rev

/-- Helper: reflection of a strictly increasing 10-mark Sidon sequence `a` with `a 0 = 0`
gives a strictly increasing 10-mark Sidon sequence `reflect10 a` with `reflect10 a 0 = 0`,
`reflect10 a 9 = a 9`, and swapped outer gaps `reflect10 a 1 = a 9 - a 8`,
`reflect10 a 9 - reflect10 a 8 = a 1`. -/
lemma sidon10_reflect_seq {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    StrictMono (reflect10 a) ∧ IsSidon (Set.range (reflect10 a)) ∧
      reflect10 a 0 = 0 ∧ reflect10 a 9 = a 9 ∧
      reflect10 a 1 = a 9 - a 8 ∧ reflect10 a 9 - reflect10 a 8 = a 1 := by
  have hc_mono : StrictMono (reflect10 a) := fun i j hij => by
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.2 hij
    have h1 := hmono hrev
    have h2 := hmono.monotone (show i.rev ≤ 9 by omega)
    dsimp only [reflect10]
    omega
  have hc_range : Set.range (reflect10 a) = (fun x => a 9 - x) '' Set.range a := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a i.rev, ⟨i.rev, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i.rev, by simp [reflect10]⟩
  have hc_sidon : IsSidon (Set.range (reflect10 a)) := by
    rw [hc_range]
    refine isSidon_reflect hS ?_
    rintro _ ⟨i, rfl⟩
    exact hmono.monotone (show i ≤ 9 by omega)
  have hc0 : reflect10 a 0 = 0 := by simp [reflect10]
  have hc9 : reflect10 a 9 = a 9 := by simp [reflect10, ha0]
  have hc1 : reflect10 a 1 = a 9 - a 8 := rfl
  have hc98 : reflect10 a 9 - reflect10 a 8 = a 1 := by
    have h8 : reflect10 a 8 = a 9 - a 1 := rfl
    have h19 := hmono (show (1 : Fin 10) < 9 by decide)
    omega
  exact ⟨hc_mono, hc_sidon, hc0, hc9, hc1, hc98⟩

/-- In any 10-mark Sidon sequence with `a 0 = 0`, the two outer gaps `a 1` and `a 9 - a 8`
are distinct. -/
lemma sidon10_outer_gaps_ne {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) : a 1 ≠ a 9 - a 8 := by
  intro heq
  have h89 := hmono (show (8 : Fin 10) < 9 by decide)
  have h01 := hmono (show (0 : Fin 10) < 1 by decide)
  have h18 := hmono (show (1 : Fin 10) < 8 by decide)
  have hsum : a 1 + a 8 = a 0 + a 9 := by omega
  rcases hS (a 1) ⟨1, rfl⟩ (a 0) ⟨0, rfl⟩ (a 8) ⟨8, rfl⟩ (a 9) ⟨9, rfl⟩ hsum with
    ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- No 10-mark Sidon sequence fits in `[0, 54]`. -/
lemma no_sidon10_le54 {a : Fin 10 → ℕ} (hmono : StrictMono a) (hS : IsSidon (Set.range a))
    (ha0 : a 0 = 0) (ha9 : a 9 ≤ 54) : False := by
  have hsym_case : ∀ {b : Fin 10 → ℕ}, StrictMono b → IsSidon (Set.range b) →
      b 0 = 0 → b 9 ≤ 54 → b 1 < b 9 - b 8 → False := by
    intro b hb_mono hbS hb0 hb9 hlt
    have h01 := hb_mono (show (0 : Fin 10) < 1 by decide)
    have h12 := hb_mono (show (1 : Fin 10) < 2 by decide)
    have h78 := hb_mono (show (7 : Fin 10) < 8 by decide)
    have h89 := hb_mono (show (8 : Fin 10) < 9 by decide)
    obtain ⟨hb81, _, _, hbo2, hlin1, hlin2, _, _, hin8_12, _, _, _, _⟩ :=
      sidon10_linear_bounds hb_mono hbS hb0
    have hchk := cert10_le54_all (L := b 9) (g1 := b 1) (g9 := b 9 - b 8) (g2 := b 2 - b 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact fact10_seq hb_mono hbS hb0 (fun _ => rfl) hchk
  rcases lt_or_gt_of_ne (sidon10_outer_gaps_ne hmono hS ha0) with hlt | hgt
  · exact hsym_case hmono hS ha0 ha9 hlt
  · obtain ⟨hc_mono, hcS, hc0, hc9, hc1, hc98⟩ := sidon10_reflect_seq hmono hS ha0
    exact hsym_case hc_mono hcS hc0 (by omega) (by omega)

private lemma no_sidon10_56_mode2 {u : Fin 10 → ℕ} (hu_mono : StrictMono u)
    (huS : IsSidon (Set.range u)) (hu0 : u 0 = 0) (hu9 : u 9 = 56)
    (hu_forb : ∀ i : Fin 10, isForb10 2 (u i) = false) : False := by
  have u01 := hu_mono (show (0 : Fin 10) < 1 by decide)
  have u12 := hu_mono (show (1 : Fin 10) < 2 by decide)
  have u78 := hu_mono (show (7 : Fin 10) < 8 by decide)
  have u89 := hu_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨hb81, _, _, _, hlin1, hlin2, _, _, hin8_12, _, _, _, _⟩ :=
    sidon10_linear_bounds hu_mono huS hu0
  have hchk := cert10_56_all (L := u 9) (g1 := u 1) (g9 := u 9 - u 8) (g2 := u 2 - u 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact fact10_seq hu_mono huS hu0 hu_forb hchk

private lemma no_sidon10_57_mode2_sym {u : Fin 10 → ℕ} (hu_mono : StrictMono u)
    (huS : IsSidon (Set.range u)) (hu0 : u 0 = 0) (hu9 : u 9 = 57)
    (hu_forb : ∀ i : Fin 10, isForb10 2 (u i) = false) (hlt : u 1 < u 9 - u 8) : False := by
  have u01 := hu_mono (show (0 : Fin 10) < 1 by decide)
  have u12 := hu_mono (show (1 : Fin 10) < 2 by decide)
  have u78 := hu_mono (show (7 : Fin 10) < 8 by decide)
  have u89 := hu_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨hb81, _, _, _, hlin1, hlin2, _, _, hin8_12, _, _, _, _⟩ :=
    sidon10_linear_bounds hu_mono huS hu0
  have hchk := cert10_57_all (L := u 9) (g1 := u 1) (g9 := u 9 - u 8) (g2 := u 2 - u 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  exact fact10_seq hu_mono huS hu0 hu_forb hchk

private lemma no_sidon10_55_mode1_sym {u : Fin 10 → ℕ} (hu_mono : StrictMono u)
    (huS : IsSidon (Set.range u)) (hu0 : u 0 = 0) (hu9 : u 9 = 55)
    (hu_forb : ∀ i : Fin 10, isForb10 1 (u i) = false) (hlt : u 1 < u 9 - u 8) : False := by
  have u01 := hu_mono (show (0 : Fin 10) < 1 by decide)
  have u12 := hu_mono (show (1 : Fin 10) < 2 by decide)
  have u78 := hu_mono (show (7 : Fin 10) < 8 by decide)
  have u89 := hu_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨hb81, _, _, _, hlin1, hlin2, _, _, hin8_12, _, _, _, _⟩ :=
    sidon10_linear_bounds hu_mono huS hu0
  have hchk := cert10_55_all (L := u 9) (g1 := u 1) (g9 := u 9 - u 8) (g2 := u 2 - u 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  exact fact10_seq hu_mono huS hu0 hu_forb hchk

/-- Exact value `H(1, 10) = 56`: `{1, ..., 56}` contains a 10-mark Golomb ruler
`{1, 2, 7, 11, 24, 27, 35, 42, 54, 56}`, and no smaller positive interval `{1, ..., M}` does. -/
theorem isLeastDGRScope_one_ten : IsLeastDGRScope 1 10 56 := by
  have hS : IsSidon (([1, 2, 7, 11, 24, 27, 35, 42, 54, 56] : List ℕ).toFinset : Set ℕ) :=
    isSidon_of_listDiffs_nodup (by decide) (by decide)
  have hEq : ([1, 2, 7, 11, 24, 27, 35, 42, 54, 56] : List ℕ).toFinset =
      ({1, 2, 7, 11, 24, 27, 35, 42, 54, 56} : Finset ℕ) := by decide
  rw [hEq] at hS
  refine ⟨by omega, ⟨{{1, 2, 7, 11, 24, 27, 35, 42, 54, 56}}, by decide, ?_, by decide⟩, ?_⟩
  · intro r hr
    simp only [mem_singleton] at hr
    subst hr
    refine ⟨?_, by decide, hS⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    omega
  intro M hMpos hMlt ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hS⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have he_bounds : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ M := fun i =>
    mem_Icc.1 (hsub (orderEmbOfFin_mem r hcard i))
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hS ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb9 : b 9 ≤ 54 := by
    have := he_bounds 0; have := he_bounds 9; dsimp only [b]; omega
  exact no_sidon10_le54 hb_mono hb_sidon (Nat.sub_self _) hb9

/-- The 56-element positive set `dgrA1 = [1, 58] \ {3, 56}` contains NO 10-mark Golomb ruler
(`Y(1, 10) ≥ 57 > 56 = H(1, 10)`). -/
theorem not_hasDGRIn_one_ten_dgrA1 : ¬ HasDGRIn 1 10 dgrA1 := by
  rintro ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hS⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have he_mem : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ 58 ∧ e i ≠ 3 ∧ e i ≠ 56 := by
    intro i
    have h := hsub (orderEmbOfFin_mem r hcard i)
    simp only [dgrA1, mem_erase, mem_Icc] at h
    exact ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hS ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  by_cases hb9_le : b 9 ≤ 54
  · exact no_sidon10_le54 hb_mono hb_sidon hb0 hb9_le
  · have he0_cases : e 0 = 1 ∨ e 0 = 2 := by
      have h0 := he_mem 0; have h9 := he_mem 9; dsimp only [b] at hb9_le; omega
    rcases he0_cases with he0 | he0
    · -- e 0 = 1 -> e 9 ∈ {57, 58} (since e 9 ≠ 56), so b 9 ∈ {56, 57} and b avoids {2, 55}
      have hb_forb2 : ∀ i : Fin 10, isForb10 2 (b i) = false := by
        intro i; have hi := he_mem i
        simp only [isForb10_two, b, he0, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      have hb9_cases : b 9 = 56 ∨ b 9 = 57 := by
        have h9 := he_mem 9; dsimp only [b] at hb9_le ⊢; omega
      rcases hb9_cases with hb9 | hb9
      · exact no_sidon10_56_mode2 hb_mono hb_sidon hb0 hb9 hb_forb2
      · rcases lt_or_gt_of_ne (sidon10_outer_gaps_ne hb_mono hb_sidon hb0) with hlt | hgt
        · exact no_sidon10_57_mode2_sym hb_mono hb_sidon hb0 hb9 hb_forb2 hlt
        · obtain ⟨hc_mono, hcS, hc0, hc9, hc1, hc98⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
          have hc_forb2 : ∀ i : Fin 10, isForb10 2 (reflect10 b i) = false := by
            intro i
            have hle : b i.rev ≤ 57 := by rw [← hb9]; exact hb_mono.monotone (show i.rev ≤ 9 by omega)
            have hbi := hb_forb2 i.rev
            dsimp only [reflect10]
            rw [hb9]
            simp only [isForb10_two, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi ⊢
            omega
          exact no_sidon10_57_mode2_sym hc_mono hcS hc0 (hc9.trans hb9) hc_forb2 (by omega)
    · -- e 0 = 2 -> e 9 ∈ {57, 58}, so b 9 ∈ {55, 56} and b avoids {1, 54}
      have hb_forb1 : ∀ i : Fin 10, isForb10 1 (b i) = false := by
        intro i; have hi := he_mem i; have hge := he_ge0 i
        simp only [isForb10_one, b, he0, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      have hb9_cases : b 9 = 55 ∨ b 9 = 56 := by
        have h9 := he_mem 9; dsimp only [b] at hb9_le ⊢; omega
      rcases hb9_cases with hb9 | hb9
      · rcases lt_or_gt_of_ne (sidon10_outer_gaps_ne hb_mono hb_sidon hb0) with hlt | hgt
        · exact no_sidon10_55_mode1_sym hb_mono hb_sidon hb0 hb9 hb_forb1 hlt
        · obtain ⟨hc_mono, hcS, hc0, hc9, hc1, hc98⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
          have hc_forb1 : ∀ i : Fin 10, isForb10 1 (reflect10 b i) = false := by
            intro i
            have hle : b i.rev ≤ 55 := by rw [← hb9]; exact hb_mono.monotone (show i.rev ≤ 9 by omega)
            have hbi := hb_forb1 i.rev
            dsimp only [reflect10]
            rw [hb9]
            simp only [isForb10_one, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi ⊢
            omega
          exact no_sidon10_55_mode1_sym hc_mono hcS hc0 (hc9.trans hb9) hc_forb1 (by omega)
      · obtain ⟨hc_mono, hcS, hc0, hc9, _, _⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
        have hc_forb2 : ∀ i : Fin 10, isForb10 2 (reflect10 b i) = false := by
          intro i
          have hle : b i.rev ≤ 56 := by rw [← hb9]; exact hb_mono.monotone (show i.rev ≤ 9 by omega)
          have hbi := hb_forb1 i.rev
          dsimp only [reflect10]
          rw [hb9]
          simp only [isForb10_one, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbi
          simp only [isForb10_two, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        exact no_sidon10_56_mode2 hc_mono hcS hc0 (hc9.trans hb9) hc_forb2

lemma dgrA1_card : dgrA1.card = 56 := by
  rw [dgrA1, card_erase_of_mem (mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩),
    card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc]

lemma dgrA1_pos : ∀ a ∈ dgrA1, 0 < a := by
  intro a ha
  simp only [dgrA1, mem_erase, mem_Icc] at ha
  omega

/-- Explicit `(I, J) = (1, 10)` counterexample: `H(1, 10) = 56`, yet the 56-element positive
set `dgrA1 = [1, 58] \ {3, 56}` contains no 10-mark Golomb ruler. -/
theorem counterexample_one_ten :
    IsLeastDGRScope 1 10 56 ∧
      (∀ a ∈ dgrA1, 0 < a) ∧ dgrA1.card = 56 ∧ ¬ HasDGRIn 1 10 dgrA1 :=
  ⟨isLeastDGRScope_one_ten, dgrA1_pos, dgrA1_card, not_hasDGRIn_one_ten_dgrA1⟩

end DisjointGolombRulersRefutation
