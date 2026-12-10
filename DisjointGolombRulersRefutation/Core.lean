/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Pure-Kernel GMP Bitmask Engine and Linear Gap Bounds (`DisjointGolombRulersRefutation.Core`)

Provides:
1. Pure-kernel GMP bitmask operations (`hasBit`, `addMark`, `allRange`) and full soundness
   proofs (`addMark_sound`, `hasBit_false_of_fresh`, `maskExact_pair`) using only kernel
   GMP `Nat` arithmetic (`+`, `/`, `%`, `^`).
2. Generic sum-of-distinct-positive-integers lower bound (`sidon_list_sum_lb`) parameterized
   over `n : ℕ`, instantiated to both 9-mark (`sidon9_linear_bounds`) and 10-mark
   (`sidon10_linear_bounds`) Sidon sequences.
3. Factored chunkable outside-in checkers:
   * `checkAForLg1g8` / `checkAForLg1g8g2` (for 9-mark rulers in `[0, 44]`),
   * `checkBForG1g8` / `checkBForG1` (for 9-mark rulers in `[0, 45] \ forbB`),
   * `check10ForLg1g9` / `check10ForLg1g9g2` (for 10-mark rulers in `[0, L] \ forb`).
-/

@[expose] public section

namespace DisjointGolombRulersRefutation.Core

open Finset
open DisjointGolombRulersRefutation

/- ### 1. Pure-kernel GMP bitmask and range primitives -/

@[inline] def absDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

lemma absDiff_comm (a b : ℕ) : absDiff a b = absDiff b a := by
  unfold absDiff
  split_ifs <;> omega

lemma absDiff_eq_sub {a b : ℕ} (h : a ≤ b) : absDiff a b = b - a := by
  simp [absDiff, h]

@[inline] def hasBit (u d : ℕ) : Bool :=
  (u / 2 ^ d) % 2 == 1

lemma hasBit_pow2 (L d : ℕ) : hasBit (2 ^ L) d = (d == L) := by
  unfold hasBit
  rcases lt_trichotomy d L with hlt | rfl | hgt
  · have hne : (d == L) = false := beq_false_of_ne (by omega)
    rw [hne]
    have hpow : 2 ^ L = 2 ^ d * 2 ^ (L - d) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : 2 ^ L / 2 ^ d = 2 ^ (L - d) := by
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have heven : 2 ^ (L - d) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, L - d = k + 1 := ⟨L - d - 1, by omega⟩
      rw [hk, Nat.pow_succ]
      omega
    rw [hdiv, heven]
    rfl
  · simp [Nat.div_self (by positivity : 0 < 2 ^ d)]
  · have hne : (d == L) = false := beq_false_of_ne (by omega)
    rw [hne]
    have hlt2 : 2 ^ L < 2 ^ d := Nat.pow_lt_pow_right (by omega) hgt
    rw [Nat.div_eq_of_lt hlt2]
    rfl

lemma hasBit_add_pow2 {u d : ℕ} (hu : hasBit u d = false) (k : ℕ) :
    hasBit (u + 2 ^ d) k = (k == d || hasBit u k) := by
  have hu0 : (u / 2 ^ d) % 2 = 0 := by
    simp only [hasBit, beq_eq_false_iff_ne] at hu
    omega
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hne : (k == d) = false := beq_false_of_ne (by omega)
    rw [hne, Bool.false_or]
    unfold hasBit
    have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (u + 2 ^ d) / 2 ^ k = u / 2 ^ k + 2 ^ (d - k) := by
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
    have heven : 2 ^ (d - k) % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, d - k = m + 1 := ⟨d - k - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      omega
    rw [hdiv]
    congr 1
    omega
  · simp only [beq_self_eq_true, Bool.true_or, hasBit]
    rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ k)]
    have : (u / 2 ^ k + 1) % 2 = 1 := by omega
    rw [this]
    rfl
  · have hne : (k == d) = false := beq_false_of_ne (by omega)
    rw [hne, Bool.false_or]
    unfold hasBit
    have hdiv_step : (u + 2 ^ d) / 2 ^ (d + 1) = u / 2 ^ (d + 1) := by
      have hpos1 : 0 < 2 ^ (d + 1) := by positivity
      have hpos0 : 0 < 2 ^ d := by positivity
      set q := u / 2 ^ (d + 1)
      set r := u % 2 ^ (d + 1)
      have hur : u = r + 2 ^ (d + 1) * q := (Nat.mod_add_div u (2 ^ (d + 1))).symm
      have hrlt : r < 2 ^ (d + 1) := Nat.mod_lt u hpos1
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, mul_comm]
      have hdiv_d : u / 2 ^ d = r / 2 ^ d + 2 * q := by
        calc u / 2 ^ d = (r + 2 ^ d * (2 * q)) / 2 ^ d := by
              congr 1; rw [hur, h2]; ring
          _ = r / 2 ^ d + 2 * q := Nat.add_mul_div_left _ _ hpos0
      have hr_div : r / 2 ^ d = 0 := by
        have hlt2 : r / 2 ^ d < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos0, ← h2]
          exact hrlt
        have hmod0 : (r / 2 ^ d) % 2 = 0 := by
          have hsum0 : (r / 2 ^ d + 2 * q) % 2 = 0 := by rw [← hdiv_d]; exact hu0
          generalize r / 2 ^ d = t at hsum0 ⊢
          omega
        generalize r / 2 ^ d = t at hlt2 hmod0 ⊢
        omega
      have hr_lt_d : r < 2 ^ d := by
        by_contra hge
        have h1 : 1 ≤ r / 2 ^ d := Nat.div_pos (Nat.le_of_not_lt hge) hpos0
        omega
      have hr_add_lt : r + 2 ^ d < 2 ^ (d + 1) := by
        rw [h2]
        omega
      calc (u + 2 ^ d) / 2 ^ (d + 1)
          = ((r + 2 ^ d) + 2 ^ (d + 1) * q) / 2 ^ (d + 1) := by
            congr 1; rw [hur]; omega
        _ = (r + 2 ^ d) / 2 ^ (d + 1) + q := Nat.add_mul_div_left _ _ hpos1
        _ = q := by rw [Nat.div_eq_of_lt hr_add_lt, Nat.zero_add]
    have hk : 2 ^ k = 2 ^ (d + 1) * 2 ^ (k - (d + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]

def addMark (x : ℕ) : List ℕ → ℕ → Option ℕ
  | [], u => some u
  | m :: ms, u =>
    let p := 2 ^ absDiff x m
    if (u / p) % 2 == 1 then none
    else addMark x ms (u + p)

def allRangeGo : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, cur, f => f cur && allRangeGo n (cur + 1) f

def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if lo ≤ hi then allRangeGo (hi - lo + 1) lo f else true

lemma allRange_go_eq_true :
    ∀ (n cur : ℕ) (f : ℕ → Bool),
      allRangeGo n cur f = true → ∀ x, cur ≤ x → x < cur + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, cur, f, h, x, h1, h2 => by
    simp only [allRangeGo, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allRange_go_eq_true n (cur + 1) f h.2 x (by omega) (by omega)

lemma allRange_eq_true {lo hi : ℕ} {f : ℕ → Bool} (h : allRange lo hi f = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) : f x = true := by
  unfold allRange at h
  have hle : lo ≤ hi := hlo.trans hhi
  simp only [hle, ↓reduceIte] at h
  exact allRange_go_eq_true (hi - lo + 1) lo f h x hlo (by omega)

/- ### 2. Sidon sets and soundness of `addMark` -/

lemma sidon_diff_inj {S : Set ℕ} (hS : IsSidon S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (_hab : a ≠ b) (hcd : c ≠ d) (heq : absDiff a b = absDiff c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold absDiff at heq
  split_ifs at heq with h1 h2 h3
  · have hsum : b + c = d + a := by omega
    rcases hS b hb d hd c hc a ha hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : b + d = c + a := by omega
    rcases hS b hb c hc d hd a ha hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : a + c = d + b := by omega
    rcases hS a ha d hd c hc b hb hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : a + d = c + b := by omega
    rcases hS a ha c hc d hd b hb hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega

def MaskExact (ms : List ℕ) (u : ℕ) : Prop :=
  ∀ d : ℕ, hasBit u d = true ↔ ∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = d

lemma maskExact_pair {L : ℕ} (hL : 0 < L) : MaskExact [0, L] (2 ^ L) := by
  intro d
  rw [hasBit_pow2]
  constructor
  · intro h
    have hd : d = L := beq_iff_eq.1 h
    rw [hd]
    refine ⟨0, by simp, L, by simp, by omega, by simp [absDiff]⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp [absDiff]
    · simp [absDiff, beq_iff_eq]
      omega
    · exact absurd rfl hab

lemma addMark_aux {S : Set ℕ} (hS : IsSidon S) {x : ℕ} (hx : x ∈ S) :
    ∀ (rem : List ℕ) (u : ℕ) (P : ℕ → Prop),
      rem.Nodup →
      (∀ m ∈ rem, m ∈ S) →
      x ∉ rem →
      (∀ d, hasBit u d = true ↔ P d) →
      (∀ m ∈ rem, ¬ P (absDiff x m)) →
      ∃ u', addMark x rem u = some u' ∧
        ∀ d, hasBit u' d = true ↔ P d ∨ ∃ m ∈ rem, absDiff x m = d
  | [], u, P, _, _, _, hu, _ => ⟨u, rfl, fun d => by simpa using hu d⟩
  | m :: rest, u, P, hnd, hsub, hxmem, hu, hnotP => by
    rw [List.nodup_cons] at hnd
    have hmS : m ∈ S := hsub m (by simp)
    have hxm : x ≠ m := fun h => hxmem (by simp [h])
    have hnotPm : ¬ P (absDiff x m) := hnotP m (by simp)
    have hbit0 : hasBit u (absDiff x m) = false := by
      cases hb : hasBit u (absDiff x m) with
      | false => rfl
      | true => exact absurd ((hu _).1 hb) hnotPm
    have hcond : ((u / 2 ^ absDiff x m) % 2 == 1) = false := hbit0
    let P' : ℕ → Prop := fun d => P d ∨ d = absDiff x m
    have hu' : ∀ d, hasBit (u + 2 ^ absDiff x m) d = true ↔ P' d := by
      intro d
      rw [hasBit_add_pow2 hbit0 d, Bool.or_eq_true, beq_iff_eq, hu d]
      tauto
    have hnotP' : ∀ m' ∈ rest, ¬ P' (absDiff x m') := by
      intro m' hm' hP'
      rcases hP' with h1 | h2
      · exact hnotP m' (by simp [hm']) h1
      · have hm'S : m' ∈ S := hsub m' (by simp [hm'])
        have hxm' : x ≠ m' := fun h => hxmem (by simp [h, hm'])
        have hmm' : m ≠ m' := fun h => hnd.1 (h ▸ hm')
        rcases sidon_diff_inj hS hx hm'S hx hmS hxm' hxm h2 with ⟨_, hEq⟩ | ⟨hEq, _⟩
        · exact hmm' hEq.symm
        · exact hxm hEq
    obtain ⟨u', hadd, hspec⟩ := addMark_aux hS hx rest (u + 2 ^ absDiff x m) P'
      hnd.2 (fun y hy => hsub y (by simp [hy])) (fun hx' => hxmem (by simp [hx'])) hu' hnotP'
    refine ⟨u', ?_, ?_⟩
    · simp only [addMark, hcond, Bool.false_eq_true, ↓reduceIte]
      exact hadd
    · intro d
      rw [hspec d]
      simp only [P', List.mem_cons]
      constructor
      · rintro ((h1 | rfl) | ⟨m', hm', rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨m, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨m', Or.inr hm', rfl⟩
      · rintro (h1 | ⟨m', rfl | hm', rfl⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨m', hm', rfl⟩

lemma addMark_sound {S : Set ℕ} (hS : IsSidon S) {ms : List ℕ} {x u : ℕ}
    (hnd : ms.Nodup) (hsub : ∀ m ∈ ms, m ∈ S) (hx : x ∈ S) (hxms : x ∉ ms)
    (hu : MaskExact ms u) :
    ∃ u', addMark x ms u = some u' ∧ MaskExact (x :: ms) u' := by
  have hnotP : ∀ m ∈ ms, ¬ (∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = absDiff x m) := by
    rintro m hm ⟨a, ha, b, hb, hab, heq⟩
    have hxm : x ≠ m := fun h => hxms (h ▸ hm)
    rcases sidon_diff_inj hS (hsub a ha) (hsub b hb) hx (hsub m hm) hab hxm heq with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hxms (h1 ▸ ha)
    · exact hxms (h2 ▸ hb)
  obtain ⟨u', hadd, hspec⟩ := addMark_aux hS hx ms u
    (fun d => ∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = d) hnd hsub hxms hu hnotP
  refine ⟨u', hadd, fun d => ?_⟩
  rw [hspec d]
  constructor
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨a, by simp [ha], b, by simp [hb], hab, rfl⟩
    · exact ⟨x, by simp, m, by simp [hm], fun h => hxms (h ▸ hm), rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inr ⟨b, hb, rfl⟩
    · exact Or.inr ⟨a, ha, absDiff_comm b a⟩
    · exact Or.inl ⟨a, ha, b, hb, hab, rfl⟩

lemma hasBit_false_of_fresh {S : Set ℕ} (hS : IsSidon S) {ms : List ℕ} {u x y : ℕ}
    (hsub : ∀ m ∈ ms, m ∈ S) (hu : MaskExact ms u)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxms : x ∉ ms) :
    hasBit u (absDiff x y) = false := by
  cases hb : hasBit u (absDiff x y) with
  | false => rfl
  | true =>
    obtain ⟨a, ha, b, hb', hab, heq⟩ := (hu _).1 hb
    rcases sidon_diff_inj hS (hsub a ha) (hsub b hb') hx hy hab hxy heq with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (h1 ▸ ha) hxms
    · exact absurd (h2 ▸ hb') hxms

/-- All positive differences `y - x` for `x` appearing before `y` in `l`. -/
def listDiffs : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs.map (fun y => y - x) ++ listDiffs xs

lemma mem_listDiffs_of_lt {l : List ℕ} (hsort : l.Pairwise (· < ·)) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : b - a ∈ listDiffs l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [listDiffs, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · exact Or.inl ⟨b, hb', rfl⟩
    · rcases List.mem_cons.1 hb with rfl | hb'
      · have := hsort.1 a ha'; omega
      · exact Or.inr (ih hsort.2 ha' hb')

lemma listDiffs_nodup_inj {l : List ℕ} (hsort : l.Pairwise (· < ·)) (hnd : (listDiffs l).Nodup)
    {a b c d : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (hab : a < b) (hcd : c < d) (heq : b - a = d - c) : a = c ∧ b = d := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [listDiffs, List.nodup_append] at hnd
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨rfl, by omega⟩
        · rcases List.mem_cons.1 hd with rfl | hd'
          · have := hsort.1 c hc'; omega
          · exfalso
            have h1 : b - a ∈ xs.map (fun y => y - a) := List.mem_map.2 ⟨b, hb', rfl⟩
            have h2 : d - c ∈ listDiffs xs := mem_listDiffs_of_lt hsort.2 hc' hd' hcd
            rw [← heq] at h2
            exact hnd.2.2 _ h1 _ h2 rfl
    · rcases List.mem_cons.1 hb with rfl | hb'
      · have := hsort.1 a ha'; omega
      · rcases List.mem_cons.1 hc with rfl | hc'
        · rcases List.mem_cons.1 hd with rfl | hd'
          · omega
          · exfalso
            have h1 : d - c ∈ xs.map (fun y => y - c) := List.mem_map.2 ⟨d, hd', rfl⟩
            have h2 : b - a ∈ listDiffs xs := mem_listDiffs_of_lt hsort.2 ha' hb' hab
            rw [heq] at h2
            exact hnd.2.2 _ h1 _ h2 rfl
        · rcases List.mem_cons.1 hd with rfl | hd'
          · have := hsort.1 c hc'; omega
          · exact ih hsort.2 hnd.2.1 ha' hb' hc' hd'

/-- Pure-kernel certificate that a strictly increasing list of `k` marks forms a Sidon set
(`IsSidon (l.toFinset : Set ℕ)`). It generates the `O(k²)` positive pairwise differences
(`listDiffs l`) and checks uniqueness via `List.Nodup` (up to `Θ(k⁴)` equality comparisons
on the difference list). -/
lemma isSidon_of_listDiffs_nodup {l : List ℕ} (hsort : l.Pairwise (· < ·))
    (hnd : (listDiffs l).Nodup) : IsSidon (l.toFinset : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  simp only [mem_coe, List.mem_toFinset] at ha hb hc hd
  by_cases hac : a = c
  · exact Or.inl ⟨hac, by omega⟩
  · by_cases had : a = d
    · exact Or.inr ⟨had, by omega⟩
    · rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hdb : d < b := by omega
        obtain ⟨h1, _⟩ := listDiffs_nodup_inj hsort hnd ha hc hd hb hlt hdb (by omega)
        exact absurd h1 had
      · have hbd : b < d := by omega
        obtain ⟨h1, _⟩ := listDiffs_nodup_inj hsort hnd hc ha hb hd hgt hbd (by omega)
        exact absurd h1 (by omega)

/- ### 3. Sum of distinct positive integers & linear gap-sum inequalities -/

lemma sum_distinct_pos :
    ∀ (n : ℕ) (D : Finset ℕ), D.card = n → (∀ d ∈ D, 0 < d) → n * (n + 1) ≤ 2 * D.sum id
  | 0, _, _, _ => by simp
  | n + 1, D, hcard, hpos => by
    have hne : D.Nonempty := card_pos.1 (by omega)
    let m := D.max' hne
    have hm : m ∈ D := max'_mem D hne
    have hle_m : n + 1 ≤ m := by
      have hsub : D ⊆ Icc 1 m := fun x hx => mem_Icc.2 ⟨hpos x hx, le_max' D x hx⟩
      have hc := card_le_card hsub
      simp only [Nat.card_Icc] at hc
      omega
    let D' := D.erase m
    have hc' : D'.card = n := by
      rw [card_erase_of_mem hm, hcard]
      omega
    have hih := sum_distinct_pos n D' hc' (fun x hx => hpos x (mem_of_mem_erase hx))
    have hsum : D'.sum id + m = D.sum id := sum_erase_add D id hm
    nlinarith

lemma sidon_list_sum_lb {n : ℕ} {a : Fin n → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (E : List (Fin n × Fin n))
    (hnd : E.Nodup) (hlt : ∀ p ∈ E, p.1 < p.2) :
    E.length * (E.length + 1) ≤ 2 * (E.map (fun p => a p.2 - a p.1)).sum := by
  let f : Fin n × Fin n → ℕ := fun p => a p.2 - a p.1
  have hinj : Set.InjOn f (E.toFinset : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    have hp' := hlt p (List.mem_toFinset.1 hp)
    have hq' := hlt q (List.mem_toFinset.1 hq)
    have h1 : a p.1 < a p.2 := hmono hp'
    have h2 : a q.1 < a q.2 := hmono hq'
    have hab : absDiff (a p.1) (a p.2) = absDiff (a q.1) (a q.2) := by
      rw [absDiff_eq_sub h1.le, absDiff_eq_sub h2.le]
      exact heq
    rcases sidon_diff_inj hS ⟨p.1, rfl⟩ ⟨p.2, rfl⟩ ⟨q.1, rfl⟩ ⟨q.2, rfl⟩
        (ne_of_lt h1) (ne_of_lt h2) hab with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Prod.ext (hmono.injective hA) (hmono.injective hB)
    · omega
  have hpos : ∀ d ∈ E.toFinset.image f, 0 < d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    have := hmono (hlt p (List.mem_toFinset.1 hp))
    dsimp only [f]
    omega
  have hcard : (E.toFinset.image f).card = E.length := by
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]
  have hsum : (E.toFinset.image f).sum id = (E.map f).sum := by
    rw [sum_image (fun x hx y hy => hinj hx hy)]
    simpa [id] using List.sum_toFinset f hnd
  have h := sum_distinct_pos E.length (E.toFinset.image f) hcard hpos
  rw [hsum] at h
  exact h

private lemma sidon_list_sum_lb_int {n : ℕ} {a : Fin n → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (E : List (Fin n × Fin n))
    (hnd : E.Nodup) (hlt : ∀ p ∈ E, p.1 < p.2) :
    ((E.length * (E.length + 1) : ℕ) : ℤ) ≤
      2 * (E.map (fun p => (a p.2 : ℤ) - (a p.1 : ℤ))).sum := by
  have hnat := sidon_list_sum_lb hmono hS E hnd hlt
  have hcast : ∀ (L : List (Fin n × Fin n)), (∀ p ∈ L, p.1 < p.2) →
      ((L.map (fun p => a p.2 - a p.1)).sum : ℤ) =
        (L.map (fun p => (a p.2 : ℤ) - (a p.1 : ℤ))).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hp : a p.1 ≤ a p.2 := (hmono (hL p (by simp))).le
      rw [Nat.cast_sub hp, ih (fun q hq => hL q (by simp [hq]))]
  have hnat' : ((E.length * (E.length + 1) : ℕ) : ℤ) ≤
      2 * ((E.map (fun p => a p.2 - a p.1)).sum : ℤ) := by
    exact_mod_cast hnat
  rwa [← hcast E hlt]

/-- Elementary gap-sum inequalities for any strictly increasing 9-mark Sidon sequence
with `a 0 = 0` and `a 8 = L`. -/
lemma sidon9_linear_bounds {a : Fin 9 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    21 ≤ a 7 - a 1 ∧
    10 ≤ a 6 - a 2 ∧
    3 ≤ a 5 - a 3 ∧
    3 ≤ (a 1 - a 0) + (a 8 - a 7) ∧
    10 ≤ (a 1 - a 0) + (a 8 - a 7) + (a 2 - a 1) + (a 7 - a 6) ∧
    120 + (a 1 - a 0) + (a 8 - a 7) ≤ 3 * a 8 ∧
    231 + 3 * ((a 1 - a 0) + (a 8 - a 7)) + ((a 2 - a 1) + (a 7 - a 6)) ≤ 6 * a 8 ∧
    351 + 6 * ((a 1 - a 0) + (a 8 - a 7)) + 3 * ((a 2 - a 1) + (a 7 - a 6)) +
      ((a 3 - a 2) + (a 6 - a 5)) ≤ 10 * a 8 := by
  have h01 : a 0 ≤ a 1 := hmono.monotone (by decide)
  have h12 : a 1 ≤ a 2 := hmono.monotone (by decide)
  have h23 : a 2 ≤ a 3 := hmono.monotone (by decide)
  have h35 : a 3 ≤ a 5 := hmono.monotone (by decide)
  have h26 : a 2 ≤ a 6 := hmono.monotone (by decide)
  have h17 : a 1 ≤ a 7 := hmono.monotone (by decide)
  have h56 : a 5 ≤ a 6 := hmono.monotone (by decide)
  have h67 : a 6 ≤ a 7 := hmono.monotone (by decide)
  have h78 : a 7 ≤ a 8 := hmono.monotone (by decide)
  have ha0z : (a 0 : ℤ) = 0 := by exact_mod_cast ha0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h17]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h26]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(3, 4), (4, 5)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h35]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (7, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h78]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (7, 8), (1, 2), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h67, h78]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h78]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h67, h78]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h56, h67, h78]; linarith [h, ha0z]

/-- Elementary gap-sum inequalities for any strictly increasing 10-mark Sidon sequence
with `a 0 = 0` and `a 9 = L`, including nested inner-span inequalities on `a 1..a 8`
and `a 2..a 7`. -/
lemma sidon10_linear_bounds {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    31 ≤ a 8 - a 1 ∧
    15 ≤ a 7 - a 2 ∧
    6 ≤ a 6 - a 3 ∧
    3 ≤ (a 1 - a 0) + (a 9 - a 8) ∧
    153 + (a 1 - a 0) + (a 9 - a 8) ≤ 3 * a 9 ∧
    300 + 3 * ((a 1 - a 0) + (a 9 - a 8)) + ((a 2 - a 1) + (a 8 - a 7)) ≤ 6 * a 9 ∧
    465 + 6 * ((a 1 - a 0) + (a 9 - a 8)) + 3 * ((a 2 - a 1) + (a 8 - a 7)) +
      ((a 3 - a 2) + (a 7 - a 6)) ≤ 10 * a 9 ∧
    630 + 10 * ((a 1 - a 0) + (a 9 - a 8)) + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
      3 * ((a 3 - a 2) + (a 7 - a 6)) + ((a 4 - a 3) + (a 6 - a 5)) ≤ 15 * a 9 ∧
    91 + ((a 2 - a 1) + (a 8 - a 7)) ≤ 3 * (a 8 - a 1) ∧
    171 + 3 * ((a 2 - a 1) + (a 8 - a 7)) + ((a 3 - a 2) + (a 7 - a 6)) ≤ 6 * (a 8 - a 1) ∧
    253 + 6 * ((a 2 - a 1) + (a 8 - a 7)) + 3 * ((a 3 - a 2) + (a 7 - a 6)) +
      ((a 4 - a 3) + (a 6 - a 5)) ≤ 10 * (a 8 - a 1) ∧
    45 + ((a 3 - a 2) + (a 7 - a 6)) ≤ 3 * (a 7 - a 2) ∧
    78 + 3 * ((a 3 - a 2) + (a 7 - a 6)) + ((a 4 - a 3) + (a 6 - a 5)) ≤ 6 * (a 7 - a 2) := by
  have h01 : a 0 ≤ a 1 := hmono.monotone (by decide)
  have h12 : a 1 ≤ a 2 := hmono.monotone (by decide)
  have h23 : a 2 ≤ a 3 := hmono.monotone (by decide)
  have h34 : a 3 ≤ a 4 := hmono.monotone (by decide)
  have h56 : a 5 ≤ a 6 := hmono.monotone (by decide)
  have h67 : a 6 ≤ a 7 := hmono.monotone (by decide)
  have h78 : a 7 ≤ a 8 := hmono.monotone (by decide)
  have h89 : a 8 ≤ a 9 := hmono.monotone (by decide)
  have h18 : a 1 ≤ a 8 := hmono.monotone (by decide)
  have h27 : a 2 ≤ a 7 := hmono.monotone (by decide)
  have h36 : a 3 ≤ a 6 := hmono.monotone (by decide)
  have ha0z : (a 0 : ℤ) = 0 := by exact_mod_cast ha0
  have hin8_12 : 91 + ((a 2 - a 1) + (a 8 - a 7)) ≤ 3 * (a 8 - a 1) := by
    have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h78, h18]; linarith [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hin8_12, ?_, ?_, ?_, ?_⟩
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (7, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    have hg : 3 ≤ (a 2 - a 1) + (a 8 - a 7) := by
      zify [h12, h78]; linarith [h]
    omega
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h27]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(3, 4), (4, 5), (5, 6)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h36]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (8, 9)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h89]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h67, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9),
       (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h34, h56, h67, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h23, h67, h78, h18]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (1, 4), (2, 5), (3, 6), (4, 7), (5, 8),
       (1, 5), (2, 6), (3, 7), (4, 8)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h23, h34, h56, h67, h78, h18]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
       (2, 4), (3, 5), (4, 6), (5, 7)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h23, h67, h27]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
       (2, 4), (3, 5), (4, 6), (5, 7),
       (2, 5), (3, 6), (4, 7)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h23, h34, h56, h67, h27]; linarith [h]

/- ### 4. Chunkable pure-kernel checkers for 9-mark and 10-mark Sidon sets -/

/-- Inner step of Fact A (`[0, 44]`, 9 marks) for fixed `(L, g1, g8, g2)`. -/
def checkAForLg1g8g2 (L g1 g8 g2 : ℕ) : Bool :=
  let b2 := 6 * L - 231
  let b3 := 10 * L - 351
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  match addMark a1 m0 u0 with
  | none => true
  | some u1 =>
    if L ≤ g8 + a1 then true
    else
      let a7 := L - g8
      if a7 - a1 < 21 || hasBit u1 g8 then true
      else
        let m1 := a1 :: m0
        match addMark a7 m1 u1 with
        | none => true
        | some u2 =>
          let s1 := g1 + g8
          if b2 < 3 * s1 + 2 then true
          else
            let rb2 := b2 - 3 * s1
            let m2 := a7 :: m1
            let a2 := a1 + g2
            if a7 ≤ a2 || hasBit u2 g2 then true
            else
              match addMark a2 m2 u2 with
              | none => true
              | some u3 =>
                let m3 := a2 :: m2
                allRange 1 (rb2 - g2) fun g7 =>
                  if a7 ≤ g7 + a2 || hasBit u3 g7 then true
                  else
                    let a6 := a7 - g7
                    if a6 - a2 < 10 then true
                    else
                      match addMark a6 m3 u3 with
                      | none => true
                      | some u4 =>
                        let s2 := g2 + g7
                        if b3 < 6 * s1 + 3 * s2 + 2 then true
                        else
                          let rb3 := b3 - 6 * s1 - 3 * s2
                          let m4 := a6 :: m3
                          allRange 1 (rb3 - 1) fun g3 =>
                            let a3 := a2 + g3
                            if a6 ≤ a3 || hasBit u4 g3 then true
                            else
                              match addMark a3 m4 u4 with
                              | none => true
                              | some u5 =>
                                let m5 := a3 :: m4
                                allRange 1 (rb3 - g3) fun g6 =>
                                  if a6 ≤ g6 + a3 || hasBit u5 g6 then true
                                  else
                                    let a5 := a6 - g6
                                    if a5 - a3 < 3 then true
                                    else
                                      match addMark a5 m5 u5 with
                                      | none => true
                                      | some u6 =>
                                        let m6 := a5 :: m5
                                        allRange (a3 + 1) (a5 - 1) fun a4 =>
                                          if hasBit u6 (a4 - a3) || hasBit u6 (a5 - a4) then true
                                          else
                                            match addMark a4 m6 u6 with
                                            | none => true
                                            | some _ =>
                                              (L == 44) && (a1 == 1) && (a2 == 5) &&
                                              (a3 == 12) && (a4 == 25) && (a5 == 27) &&
                                              (a6 == 35) && (a7 == 41)

def checkAForLg1g8 (L g1 g8 : ℕ) : Bool :=
  let b2 := 6 * L - 231
  let s1 := g1 + g8
  if b2 < 3 * s1 + 2 then true
  else
    let rb2 := b2 - 3 * s1
    allRange 1 (rb2 - 1) (checkAForLg1g8g2 L g1 g8)

def checkAForLg1 (L g1 : ℕ) : Bool :=
  let b1 := 3 * L - 120
  allRange (g1 + 1) (b1 - g1) (checkAForLg1g8 L g1)

/-- Forbidden translated marks in Fact B (`[0, 45]`, corresponding to `rA ∪ {2}` shifted by `-1`). -/
def isForbB (x : ℕ) : Bool :=
  x == 1 || x == 2 || x == 3 || x == 7 || x == 14 ||
  x == 27 || x == 29 || x == 37 || x == 43

def checkBForG1g8 (g1 g8 : ℕ) : Bool :=
  let L := 45
  let b2 := 39
  let b3 := 99
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  if isForbB a1 then true
  else
    match addMark a1 m0 u0 with
    | none => true
    | some u1 =>
      if L ≤ g8 + a1 then true
      else
        let a7 := L - g8
        if isForbB a7 || a7 - a1 < 21 || hasBit u1 g8 then true
        else
          let m1 := a1 :: m0
          match addMark a7 m1 u1 with
          | none => true
          | some u2 =>
            let s1 := g1 + g8
            if b2 < 3 * s1 + 2 then true
            else
              let rb2 := b2 - 3 * s1
              let m2 := a7 :: m1
              allRange 1 (rb2 - 1) fun g2 =>
                let a2 := a1 + g2
                if a7 ≤ a2 || isForbB a2 || hasBit u2 g2 then true
                else
                  match addMark a2 m2 u2 with
                  | none => true
                  | some u3 =>
                    let m3 := a2 :: m2
                    allRange 1 (rb2 - g2) fun g7 =>
                      if a7 ≤ g7 + a2 || hasBit u3 g7 then true
                      else
                        let a6 := a7 - g7
                        if isForbB a6 || a6 - a2 < 10 then true
                        else
                          match addMark a6 m3 u3 with
                          | none => true
                          | some u4 =>
                            let s2 := g2 + g7
                            if b3 < 6 * s1 + 3 * s2 + 2 then true
                            else
                              let rb3 := b3 - 6 * s1 - 3 * s2
                              let m4 := a6 :: m3
                              allRange 1 (rb3 - 1) fun g3 =>
                                let a3 := a2 + g3
                                if a6 ≤ a3 || isForbB a3 || hasBit u4 g3 then true
                                else
                                  match addMark a3 m4 u4 with
                                  | none => true
                                  | some u5 =>
                                    let m5 := a3 :: m4
                                    allRange 1 (rb3 - g3) fun g6 =>
                                      if a6 ≤ g6 + a3 || hasBit u5 g6 then true
                                      else
                                        let a5 := a6 - g6
                                        if isForbB a5 || a5 - a3 < 3 then true
                                        else
                                          match addMark a5 m5 u5 with
                                          | none => true
                                          | some u6 =>
                                            let m6 := a5 :: m5
                                            allRange (a3 + 1) (a5 - 1) fun a4 =>
                                              if isForbB a4 || hasBit u6 (a4 - a3) ||
                                                 hasBit u6 (a5 - a4) then true
                                              else
                                                match addMark a4 m6 u6 with
                                                | none => true
                                                | some _ => false

def checkBForG1 (g1 : ℕ) : Bool :=
  allRange 1 (15 - g1) (checkBForG1g8 g1)

/-- Forbidden-mark predicates for the `(I = 1, J = 10)` refutation on `dgrA1 = [1, 58] \ {3, 56}`:
* `mode = 0`: no forbidden marks (`L ≤ 54`, certifying `H(1, 10) = 56`),
* `mode = 1`: `{1, 54}` forbidden (`a 0 = 2`, `L = 55`),
* `mode = 2`: `{2, 55}` forbidden (`a 0 = 1`, `L = 56` or `L = 57`). -/
@[inline] def isForb10 (mode x : ℕ) : Bool :=
  if mode == 1 then (x == 1 || x == 54)
  else if mode == 2 then (x == 2 || x == 55)
  else false

@[simp] lemma isForb10_zero (x : ℕ) : isForb10 0 x = false := rfl
@[simp] lemma isForb10_one (x : ℕ) : isForb10 1 x = (x == 1 || x == 54) := rfl
@[simp] lemma isForb10_two (x : ℕ) : isForb10 2 x = (x == 2 || x == 55) := rfl

/-- Inner step of the 10-mark outside-in checker for fixed `(mode, L, g1, g9, g2)`. -/
def check10ForLg1g9g2 (mode L g1 g9 g2 : ℕ) : Bool :=
  let b2 := 6 * L - 300
  let b3 := 10 * L - 465
  let b4 := 15 * L - 630
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  if isForb10 mode a1 then true
  else
    match addMark a1 m0 u0 with
    | none => true
    | some u1 =>
      if L ≤ g9 + a1 then true
      else
        let a8 := L - g9
        if isForb10 mode a8 || a8 - a1 < 31 || hasBit u1 g9 then true
        else
          let m1 := a1 :: m0
          match addMark a8 m1 u1 with
          | none => true
          | some u2 =>
            let s1 := g1 + g9
            if b2 < 3 * s1 + 2 then true
            else
              let rb2 := min (b2 - 3 * s1) (3 * (a8 - a1) - 91)
              if rb2 < 2 then true
              else
                let m2 := a8 :: m1
                let a2 := a1 + g2
                if a8 ≤ a2 || isForb10 mode a2 || hasBit u2 g2 then true
                else
                  match addMark a2 m2 u2 with
                  | none => true
                  | some u3 =>
                    let m3 := a2 :: m2
                    allRange 1 (rb2 - g2) fun g8 =>
                      if a8 ≤ g8 + a2 || hasBit u3 g8 then true
                      else
                        let a7 := a8 - g8
                        if isForb10 mode a7 || a7 - a2 < 15 then true
                        else
                          match addMark a7 m3 u3 with
                          | none => true
                          | some u4 =>
                            let s2 := g2 + g8
                            if b3 < 6 * s1 + 3 * s2 + 2 then true
                            else if 6 * (a8 - a1) < 171 + 3 * s2 + 2 then true
                            else
                              let rb3 := min (min (b3 - 6 * s1 - 3 * s2) (3 * (a7 - a2) - 45))
                                (6 * (a8 - a1) - 171 - 3 * s2)
                              if rb3 < 2 then true
                              else
                                let m4 := a7 :: m3
                                allRange 1 (rb3 - 1) fun g3 =>
                                  let a3 := a2 + g3
                                  if a7 ≤ a3 || isForb10 mode a3 || hasBit u4 g3 then true
                                  else
                                    match addMark a3 m4 u4 with
                                    | none => true
                                    | some u5 =>
                                      let m5 := a3 :: m4
                                      allRange 1 (rb3 - g3) fun g7 =>
                                        if a7 ≤ g7 + a3 || hasBit u5 g7 then true
                                        else
                                          let a6 := a7 - g7
                                          if isForb10 mode a6 || a6 - a3 < 6 then true
                                          else
                                            match addMark a6 m5 u5 with
                                            | none => true
                                            | some u6 =>
                                              let s3 := g3 + g7
                                              if b4 < 10 * s1 + 6 * s2 + 3 * s3 + 2 then true
                                              else if 10 * (a8 - a1) < 253 + 6 * s2 + 3 * s3 + 2 then true
                                              else if 6 * (a7 - a2) < 78 + 3 * s3 + 2 then true
                                              else
                                                let rb4 := min
                                                  (min (b4 - 10 * s1 - 6 * s2 - 3 * s3)
                                                    (10 * (a8 - a1) - 253 - 6 * s2 - 3 * s3))
                                                  (6 * (a7 - a2) - 78 - 3 * s3)
                                                if rb4 < 2 then true
                                                else
                                                  let m6 := a6 :: m5
                                                  allRange 1 (rb4 - 1) fun g4 =>
                                                    let a4 := a3 + g4
                                                    if a6 ≤ a4 || isForb10 mode a4 ||
                                                       hasBit u6 g4 then true
                                                    else
                                                      match addMark a4 m6 u6 with
                                                      | none => true
                                                      | some u7 =>
                                                        let m7 := a4 :: m6
                                                        allRange 1 (rb4 - g4) fun g6 =>
                                                          if a6 ≤ g6 + a4 || hasBit u7 g6 then true
                                                          else
                                                            let a5 := a6 - g6
                                                            if isForb10 mode a5 ||
                                                               hasBit u7 (a5 - a4) then true
                                                            else
                                                              match addMark a5 m7 u7 with
                                                              | none => true
                                                              | some _ => false

def check10ForLg1g9 (mode L g1 g9 : ℕ) : Bool :=
  let b2 := 6 * L - 300
  let s1 := g1 + g9
  if L ≤ g9 + g1 then true
  else
    let a8 := L - g9
    if b2 < 3 * s1 + 2 then true
    else
      let rb2 := min (b2 - 3 * s1) (3 * (a8 - g1) - 91)
      if rb2 < 2 then true
      else allRange 1 (rb2 - 1) (check10ForLg1g9g2 mode L g1 g9)

end DisjointGolombRulersRefutation.Core
