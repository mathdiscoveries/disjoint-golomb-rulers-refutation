/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Core
public import Mathlib.Tactic.IntervalCases
public import DisjointGolombRulersRefutation.Certs.C10_le54_00
public import DisjointGolombRulersRefutation.Certs.C10_le54_01
public import DisjointGolombRulersRefutation.Certs.C10_m1_55_00
public import DisjointGolombRulersRefutation.Certs.C10_m1_55_01
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_00
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_01
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_02
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_03
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_04
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_05
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_06
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_07
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_08
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_09
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_10
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_11
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_12
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_13
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_14
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_15
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_16
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_17
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_18
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_19
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_20
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_21
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_22
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_23
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_24
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_25
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_26
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_27
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_28
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_29
public import DisjointGolombRulersRefutation.Certs.C10_m2_56_30
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_00
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_01
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_02
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_03
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_04
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_05
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_06
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_07
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_08
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_09
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_10
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_11
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_12
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_13
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_14
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_15
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_16
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_17
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_18
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_19
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_20
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_21
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_22
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_23
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_24
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_25
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_26
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_27
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_28
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_29
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_30
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_31
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_32
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_33
public import DisjointGolombRulersRefutation.Certs.C10_m2_57_34

@[expose] public section

namespace DisjointGolombRulersRefutation.Certs

open DisjointGolombRulersRefutation.Core

lemma cert10_le54_all {L g1 g9 g2 : ℕ}
    (hL_lo : 52 ≤ L) (hL_hi : L ≤ 54)
    (hg1_lo : 1 ≤ g1) (hg9_lo : 1 ≤ g9) (hsym : g1 < g9)
    (hs1 : g1 + g9 ≤ 3 * L - 153) (hLgt : g1 + g9 < L)
    (hb2 : 3 * (g1 + g9) + 2 ≤ 6 * L - 300)
    (hg2_lo : 1 ≤ g2) (hg2_hi1 : g2 + 1 ≤ 6 * L - 300 - 3 * (g1 + g9))
    (hg2_hi2 : g2 + 1 ≤ 3 * (L - g9 - g1) - 91) :
    check10ForLg1g9g2 0 L g1 g9 g2 = true := by
  interval_cases L
  · have hg1_hi : g1 ≤ 1 := by omega
    interval_cases g1
    · have hg9_lo' : 2 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 2 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_52_1_2 (by omega) (by omega)
  · have hg1_hi : g1 ≤ 2 := by omega
    interval_cases g1
    · have hg9_lo' : 2 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 5 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_53_1_2 (by omega) (by omega)
      · exact allRange_eq_true c10_0_53_1_3 (by omega) (by omega)
      · exact allRange_eq_true c10_0_53_1_4 (by omega) (by omega)
      · omega
    · have hg9_lo' : 3 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 4 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_53_2_3 (by omega) (by omega)
      · omega
  · have hg1_hi : g1 ≤ 4 := by omega
    interval_cases g1
    · have hg9_lo' : 2 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 8 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_54_1_2 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_1_3 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_1_4 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_1_5 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_1_6 (by omega) (by omega)
      · omega
      · omega
    · have hg9_lo' : 3 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 7 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_54_2_3 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_2_4 (by omega) (by omega)
      · exact allRange_eq_true c10_0_54_2_5 (by omega) (by omega)
      · omega
      · omega
    · have hg9_lo' : 4 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 6 := by omega
      interval_cases g9
      · exact allRange_eq_true c10_0_54_3_4 (by omega) (by omega)
      · omega
      · omega
    · have hg9_lo' : 5 ≤ g9 := by omega
      have hg9_hi' : g9 ≤ 5 := by omega
      interval_cases g9
      · omega

lemma cert10_55_all {L g1 g9 g2 : ℕ}
    (hL_lo : 55 ≤ L) (hL_hi : L ≤ 55)
    (hg1_lo : 1 ≤ g1) (hg9_lo : 1 ≤ g9) (hsym : g1 < g9)
    (hs1 : g1 + g9 ≤ 3 * L - 153) (hLgt : g1 + g9 < L)
    (hb2 : 3 * (g1 + g9) + 2 ≤ 6 * L - 300)
    (hg2_lo : 1 ≤ g2) (hg2_hi1 : g2 + 1 ≤ 6 * L - 300 - 3 * (g1 + g9))
    (hg2_hi2 : g2 + 1 ≤ 3 * (L - g9 - g1) - 91) :
    check10ForLg1g9g2 1 L g1 g9 g2 = true := by
  have hLeq : L = 55 := by omega
  subst hLeq
  have hg1_hi : g1 ≤ 5 := by omega
  interval_cases g1
  · have hg9_lo' : 2 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 11 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_1_55_1_2 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_3 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_4 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_5 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_6 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_7 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_1_8 (by omega) (by omega)
    · omega
    · omega
    · omega
  · have hg9_lo' : 3 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 10 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_1_55_2_3 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_2_4 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_2_5 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_2_6 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_2_7 (by omega) (by omega)
    · omega
    · omega
    · omega
  · have hg9_lo' : 4 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 9 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_1_55_3_4 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_3_5 (by omega) (by omega)
    · exact allRange_eq_true c10_1_55_3_6 (by omega) (by omega)
    · omega
    · omega
    · omega
  · have hg9_lo' : 5 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 8 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_1_55_4_5 (by omega) (by omega)
    · omega
    · omega
    · omega
  · have hg9_lo' : 6 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 7 := by omega
    interval_cases g9
    · omega
    · omega

lemma cert10_56_all {L g1 g9 g2 : ℕ}
    (hL_lo : 56 ≤ L) (hL_hi : L ≤ 56)
    (hg1_lo : 1 ≤ g1) (hg9_lo : 1 ≤ g9) 
    (hs1 : g1 + g9 ≤ 3 * L - 153) (hLgt : g1 + g9 < L)
    (hb2 : 3 * (g1 + g9) + 2 ≤ 6 * L - 300)
    (hg2_lo : 1 ≤ g2) (hg2_hi1 : g2 + 1 ≤ 6 * L - 300 - 3 * (g1 + g9))
    (hg2_hi2 : g2 + 1 ≤ 3 * (L - g9 - g1) - 91) :
    check10ForLg1g9g2 2 L g1 g9 g2 = true := by
  have hLeq : L = 56 := by omega
  subst hLeq
  have hg1_hi : g1 ≤ 14 := by omega
  interval_cases g1
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 14 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_1_1 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 3
      · exact allRange_eq_true c10_2_56_1_2_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 4
        · exact allRange_eq_true c10_2_56_1_2_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 5
          · exact allRange_eq_true c10_2_56_1_2_p2 (by omega) (by omega)
          ·
            by_cases hcut_3 : g2 ≤ 6
            · exact allRange_eq_true c10_2_56_1_2_p3 (by omega) (by omega)
            ·
              by_cases hcut_4 : g2 ≤ 7
              · exact allRange_eq_true c10_2_56_1_2_p4 (by omega) (by omega)
              ·
                by_cases hcut_5 : g2 ≤ 9
                · exact allRange_eq_true c10_2_56_1_2_p5 (by omega) (by omega)
                ·
                  by_cases hcut_6 : g2 ≤ 12
                  · exact allRange_eq_true c10_2_56_1_2_p6 (by omega) (by omega)
                  ·
                    exact allRange_eq_true c10_2_56_1_2_p7 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 4
      · exact allRange_eq_true c10_2_56_1_3_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 5
        · exact allRange_eq_true c10_2_56_1_3_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 7
          · exact allRange_eq_true c10_2_56_1_3_p2 (by omega) (by omega)
          ·
            by_cases hcut_3 : g2 ≤ 11
            · exact allRange_eq_true c10_2_56_1_3_p3 (by omega) (by omega)
            ·
              exact allRange_eq_true c10_2_56_1_3_p4 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 4
      · exact allRange_eq_true c10_2_56_1_4_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 7
        · exact allRange_eq_true c10_2_56_1_4_p1 (by omega) (by omega)
        ·
          exact allRange_eq_true c10_2_56_1_4_p2 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 2
      · exact allRange_eq_true c10_2_56_1_5_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 10
        · exact allRange_eq_true c10_2_56_1_5_p1 (by omega) (by omega)
        ·
          exact allRange_eq_true c10_2_56_1_5_p2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_1_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_1_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_1_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_1_9 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_1_10 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 13 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_2_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_2_9 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 12 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_3_1 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 3
      · exact allRange_eq_true c10_2_56_3_2_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 7
        · exact allRange_eq_true c10_2_56_3_2_p1 (by omega) (by omega)
        ·
          exact allRange_eq_true c10_2_56_3_2_p2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_3_8 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 11 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_4_1 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 5
      · exact allRange_eq_true c10_2_56_4_2_p0 (by omega) (by omega)
      ·
        exact allRange_eq_true c10_2_56_4_2_p1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_4_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_4_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_4_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_4_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_4_7 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 10 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_5_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_5_2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_5_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_5_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_5_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_5_6 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 9 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_6_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_6_2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_6_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_6_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_6_5 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 8 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_7_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_7_2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_7_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_7_4 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 7 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_8_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_8_2 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_8_3 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 6 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_9_1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_56_9_2 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 5 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_56_10_1 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 4 := by omega
    interval_cases g9
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 3 := by omega
    interval_cases g9
    · omega
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 2 := by omega
    interval_cases g9
    · omega
    · omega
  · have hg9_lo' : 1 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 1 := by omega
    interval_cases g9
    · omega

lemma cert10_57_all {L g1 g9 g2 : ℕ}
    (hL_lo : 57 ≤ L) (hL_hi : L ≤ 57)
    (hg1_lo : 1 ≤ g1) (hg9_lo : 1 ≤ g9) (hsym : g1 < g9)
    (hs1 : g1 + g9 ≤ 3 * L - 153) (hLgt : g1 + g9 < L)
    (hb2 : 3 * (g1 + g9) + 2 ≤ 6 * L - 300)
    (hg2_lo : 1 ≤ g2) (hg2_hi1 : g2 + 1 ≤ 6 * L - 300 - 3 * (g1 + g9))
    (hg2_hi2 : g2 + 1 ≤ 3 * (L - g9 - g1) - 91) :
    check10ForLg1g9g2 2 L g1 g9 g2 = true := by
  have hLeq : L = 57 := by omega
  subst hLeq
  have hg1_hi : g1 ≤ 8 := by omega
  interval_cases g1
  · have hg9_lo' : 2 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 17 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_57_1_2 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 4
      · exact allRange_eq_true c10_2_57_1_3_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 5
        · exact allRange_eq_true c10_2_57_1_3_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 6
          · exact allRange_eq_true c10_2_57_1_3_p2 (by omega) (by omega)
          ·
            by_cases hcut_3 : g2 ≤ 7
            · exact allRange_eq_true c10_2_57_1_3_p3 (by omega) (by omega)
            ·
              by_cases hcut_4 : g2 ≤ 8
              · exact allRange_eq_true c10_2_57_1_3_p4 (by omega) (by omega)
              ·
                by_cases hcut_5 : g2 ≤ 9
                · exact allRange_eq_true c10_2_57_1_3_p5 (by omega) (by omega)
                ·
                  by_cases hcut_6 : g2 ≤ 11
                  · exact allRange_eq_true c10_2_57_1_3_p6 (by omega) (by omega)
                  ·
                    by_cases hcut_7 : g2 ≤ 14
                    · exact allRange_eq_true c10_2_57_1_3_p7 (by omega) (by omega)
                    ·
                      exact allRange_eq_true c10_2_57_1_3_p8 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 2
      · exact allRange_eq_true c10_2_57_1_4_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 5
        · exact allRange_eq_true c10_2_57_1_4_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 6
          · exact allRange_eq_true c10_2_57_1_4_p2 (by omega) (by omega)
          ·
            by_cases hcut_3 : g2 ≤ 7
            · exact allRange_eq_true c10_2_57_1_4_p3 (by omega) (by omega)
            ·
              by_cases hcut_4 : g2 ≤ 9
              · exact allRange_eq_true c10_2_57_1_4_p4 (by omega) (by omega)
              ·
                by_cases hcut_5 : g2 ≤ 12
                · exact allRange_eq_true c10_2_57_1_4_p5 (by omega) (by omega)
                ·
                  exact allRange_eq_true c10_2_57_1_4_p6 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 2
      · exact allRange_eq_true c10_2_57_1_5_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 5
        · exact allRange_eq_true c10_2_57_1_5_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 8
          · exact allRange_eq_true c10_2_57_1_5_p2 (by omega) (by omega)
          ·
            exact allRange_eq_true c10_2_57_1_5_p3 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 2
      · exact allRange_eq_true c10_2_57_1_6_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 3
        · exact allRange_eq_true c10_2_57_1_6_p1 (by omega) (by omega)
        ·
          by_cases hcut_2 : g2 ≤ 10
          · exact allRange_eq_true c10_2_57_1_6_p2 (by omega) (by omega)
          ·
            exact allRange_eq_true c10_2_57_1_6_p3 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 3
      · exact allRange_eq_true c10_2_57_1_7_p0 (by omega) (by omega)
      ·
        exact allRange_eq_true c10_2_57_1_7_p1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_1_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_1_9 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_1_10 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_1_11 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_1_12 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 3 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 16 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_57_2_3 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_4 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_9 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_10 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_2_11 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 4 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 15 := by omega
    interval_cases g9
    · by_cases hcut_0 : g2 ≤ 5
      · exact allRange_eq_true c10_2_57_3_4_p0 (by omega) (by omega)
      ·
        by_cases hcut_1 : g2 ≤ 9
        · exact allRange_eq_true c10_2_57_3_4_p1 (by omega) (by omega)
        ·
          exact allRange_eq_true c10_2_57_3_4_p2 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 5
      · exact allRange_eq_true c10_2_57_3_5_p0 (by omega) (by omega)
      ·
        exact allRange_eq_true c10_2_57_3_5_p1 (by omega) (by omega)
    · by_cases hcut_0 : g2 ≤ 8
      · exact allRange_eq_true c10_2_57_3_6_p0 (by omega) (by omega)
      ·
        exact allRange_eq_true c10_2_57_3_6_p1 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_3_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_3_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_3_9 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_3_10 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 5 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 14 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_57_4_5 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_4_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_4_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_4_8 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_4_9 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 6 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 13 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_57_5_6 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_5_7 (by omega) (by omega)
    · exact allRange_eq_true c10_2_57_5_8 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 7 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 12 := by omega
    interval_cases g9
    · exact allRange_eq_true c10_2_57_6_7 (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 8 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 11 := by omega
    interval_cases g9
    · omega
    · omega
    · omega
    · omega
  · have hg9_lo' : 9 ≤ g9 := by omega
    have hg9_hi' : g9 ≤ 10 := by omega
    interval_cases g9
    · omega
    · omega

end DisjointGolombRulersRefutation.Certs
