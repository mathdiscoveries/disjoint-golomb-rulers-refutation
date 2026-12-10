/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Core

@[expose] public section

namespace DisjointGolombRulersRefutation.Certs

open DisjointGolombRulersRefutation.Core

lemma c10_2_56_6_3 : allRange 1 8 (check10ForLg1g9g2 2 56 6 3) = true := by decide +kernel
lemma c10_2_56_6_4 : allRange 1 5 (check10ForLg1g9g2 2 56 6 4) = true := by decide +kernel
lemma c10_2_56_6_5 : allRange 1 2 (check10ForLg1g9g2 2 56 6 5) = true := by decide +kernel
lemma c10_2_56_7_1 : allRange 1 11 (check10ForLg1g9g2 2 56 7 1) = true := by decide +kernel
lemma c10_2_56_7_2 : allRange 1 8 (check10ForLg1g9g2 2 56 7 2) = true := by decide +kernel
lemma c10_2_56_7_3 : allRange 1 5 (check10ForLg1g9g2 2 56 7 3) = true := by decide +kernel
lemma c10_2_56_7_4 : allRange 1 2 (check10ForLg1g9g2 2 56 7 4) = true := by decide +kernel
lemma c10_2_56_8_1 : allRange 1 8 (check10ForLg1g9g2 2 56 8 1) = true := by decide +kernel
lemma c10_2_56_8_2 : allRange 1 5 (check10ForLg1g9g2 2 56 8 2) = true := by decide +kernel
lemma c10_2_56_8_3 : allRange 1 2 (check10ForLg1g9g2 2 56 8 3) = true := by decide +kernel
lemma c10_2_56_9_1 : allRange 1 5 (check10ForLg1g9g2 2 56 9 1) = true := by decide +kernel
lemma c10_2_56_9_2 : allRange 1 2 (check10ForLg1g9g2 2 56 9 2) = true := by decide +kernel
lemma c10_2_56_10_1 : allRange 1 2 (check10ForLg1g9g2 2 56 10 1) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
