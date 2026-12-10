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

lemma c10_2_56_1_7 : allRange 1 11 (check10ForLg1g9g2 2 56 1 7) = true := by decide +kernel
lemma c10_2_56_1_8 : allRange 1 8 (check10ForLg1g9g2 2 56 1 8) = true := by decide +kernel
lemma c10_2_56_1_9 : allRange 1 5 (check10ForLg1g9g2 2 56 1 9) = true := by decide +kernel
lemma c10_2_56_1_10 : allRange 1 2 (check10ForLg1g9g2 2 56 1 10) = true := by decide +kernel
lemma c10_2_56_2_1 : allRange 1 26 (check10ForLg1g9g2 2 56 2 1) = true := by decide +kernel
lemma c10_2_56_2_2 : allRange 1 23 (check10ForLg1g9g2 2 56 2 2) = true := by decide +kernel
lemma c10_2_56_2_3 : allRange 1 20 (check10ForLg1g9g2 2 56 2 3) = true := by decide +kernel
lemma c10_2_56_2_4 : allRange 1 17 (check10ForLg1g9g2 2 56 2 4) = true := by decide +kernel
lemma c10_2_56_2_5 : allRange 1 14 (check10ForLg1g9g2 2 56 2 5) = true := by decide +kernel
lemma c10_2_56_2_6 : allRange 1 11 (check10ForLg1g9g2 2 56 2 6) = true := by decide +kernel
lemma c10_2_56_2_7 : allRange 1 8 (check10ForLg1g9g2 2 56 2 7) = true := by decide +kernel
lemma c10_2_56_2_8 : allRange 1 5 (check10ForLg1g9g2 2 56 2 8) = true := by decide +kernel
lemma c10_2_56_2_9 : allRange 1 2 (check10ForLg1g9g2 2 56 2 9) = true := by decide +kernel
lemma c10_2_56_3_1 : allRange 1 23 (check10ForLg1g9g2 2 56 3 1) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
