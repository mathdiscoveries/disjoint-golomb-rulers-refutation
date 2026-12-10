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

lemma c10_0_54_1_3 : allRange 1 11 (check10ForLg1g9g2 0 54 1 3) = true := by decide +kernel
lemma c10_0_54_1_4 : allRange 1 8 (check10ForLg1g9g2 0 54 1 4) = true := by decide +kernel
lemma c10_0_54_1_5 : allRange 1 5 (check10ForLg1g9g2 0 54 1 5) = true := by decide +kernel
lemma c10_0_54_1_6 : allRange 1 2 (check10ForLg1g9g2 0 54 1 6) = true := by decide +kernel
lemma c10_0_54_2_3 : allRange 1 8 (check10ForLg1g9g2 0 54 2 3) = true := by decide +kernel
lemma c10_0_54_2_4 : allRange 1 5 (check10ForLg1g9g2 0 54 2 4) = true := by decide +kernel
lemma c10_0_54_2_5 : allRange 1 2 (check10ForLg1g9g2 0 54 2 5) = true := by decide +kernel
lemma c10_0_54_3_4 : allRange 1 2 (check10ForLg1g9g2 0 54 3 4) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
