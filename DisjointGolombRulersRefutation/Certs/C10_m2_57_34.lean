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

lemma c10_2_57_4_6 : allRange 1 11 (check10ForLg1g9g2 2 57 4 6) = true := by decide +kernel
lemma c10_2_57_4_7 : allRange 1 8 (check10ForLg1g9g2 2 57 4 7) = true := by decide +kernel
lemma c10_2_57_4_8 : allRange 1 5 (check10ForLg1g9g2 2 57 4 8) = true := by decide +kernel
lemma c10_2_57_4_9 : allRange 1 2 (check10ForLg1g9g2 2 57 4 9) = true := by decide +kernel
lemma c10_2_57_5_6 : allRange 1 8 (check10ForLg1g9g2 2 57 5 6) = true := by decide +kernel
lemma c10_2_57_5_7 : allRange 1 5 (check10ForLg1g9g2 2 57 5 7) = true := by decide +kernel
lemma c10_2_57_5_8 : allRange 1 2 (check10ForLg1g9g2 2 57 5 8) = true := by decide +kernel
lemma c10_2_57_6_7 : allRange 1 2 (check10ForLg1g9g2 2 57 6 7) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
