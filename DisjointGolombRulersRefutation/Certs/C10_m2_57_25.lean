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

lemma c10_2_57_1_9 : allRange 1 11 (check10ForLg1g9g2 2 57 1 9) = true := by decide +kernel
lemma c10_2_57_1_10 : allRange 1 8 (check10ForLg1g9g2 2 57 1 10) = true := by decide +kernel
lemma c10_2_57_1_11 : allRange 1 5 (check10ForLg1g9g2 2 57 1 11) = true := by decide +kernel
lemma c10_2_57_1_12 : allRange 1 2 (check10ForLg1g9g2 2 57 1 12) = true := by decide +kernel
lemma c10_2_57_2_3 : allRange 1 26 (check10ForLg1g9g2 2 57 2 3) = true := by decide +kernel
lemma c10_2_57_2_4 : allRange 1 23 (check10ForLg1g9g2 2 57 2 4) = true := by decide +kernel
lemma c10_2_57_2_5 : allRange 1 20 (check10ForLg1g9g2 2 57 2 5) = true := by decide +kernel
lemma c10_2_57_2_6 : allRange 1 17 (check10ForLg1g9g2 2 57 2 6) = true := by decide +kernel
lemma c10_2_57_2_7 : allRange 1 14 (check10ForLg1g9g2 2 57 2 7) = true := by decide +kernel
lemma c10_2_57_2_8 : allRange 1 11 (check10ForLg1g9g2 2 57 2 8) = true := by decide +kernel
lemma c10_2_57_2_9 : allRange 1 8 (check10ForLg1g9g2 2 57 2 9) = true := by decide +kernel
lemma c10_2_57_2_10 : allRange 1 5 (check10ForLg1g9g2 2 57 2 10) = true := by decide +kernel
lemma c10_2_57_2_11 : allRange 1 2 (check10ForLg1g9g2 2 57 2 11) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
