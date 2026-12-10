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

lemma c10_1_55_1_2 : allRange 1 20 (check10ForLg1g9g2 1 55 1 2) = true := by decide +kernel
lemma c10_1_55_1_3 : allRange 1 17 (check10ForLg1g9g2 1 55 1 3) = true := by decide +kernel
lemma c10_1_55_1_4 : allRange 1 14 (check10ForLg1g9g2 1 55 1 4) = true := by decide +kernel
lemma c10_1_55_1_5 : allRange 1 11 (check10ForLg1g9g2 1 55 1 5) = true := by decide +kernel
lemma c10_1_55_1_6 : allRange 1 8 (check10ForLg1g9g2 1 55 1 6) = true := by decide +kernel
lemma c10_1_55_1_7 : allRange 1 5 (check10ForLg1g9g2 1 55 1 7) = true := by decide +kernel
lemma c10_1_55_1_8 : allRange 1 2 (check10ForLg1g9g2 1 55 1 8) = true := by decide +kernel
lemma c10_1_55_2_3 : allRange 1 14 (check10ForLg1g9g2 1 55 2 3) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
