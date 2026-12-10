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

lemma c10_1_55_2_4 : allRange 1 11 (check10ForLg1g9g2 1 55 2 4) = true := by decide +kernel
lemma c10_1_55_2_5 : allRange 1 8 (check10ForLg1g9g2 1 55 2 5) = true := by decide +kernel
lemma c10_1_55_2_6 : allRange 1 5 (check10ForLg1g9g2 1 55 2 6) = true := by decide +kernel
lemma c10_1_55_2_7 : allRange 1 2 (check10ForLg1g9g2 1 55 2 7) = true := by decide +kernel
lemma c10_1_55_3_4 : allRange 1 8 (check10ForLg1g9g2 1 55 3 4) = true := by decide +kernel
lemma c10_1_55_3_5 : allRange 1 5 (check10ForLg1g9g2 1 55 3 5) = true := by decide +kernel
lemma c10_1_55_3_6 : allRange 1 2 (check10ForLg1g9g2 1 55 3 6) = true := by decide +kernel
lemma c10_1_55_4_5 : allRange 1 2 (check10ForLg1g9g2 1 55 4 5) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
