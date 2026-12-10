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

lemma c10_2_56_5_3 : allRange 1 11 (check10ForLg1g9g2 2 56 5 3) = true := by decide +kernel
lemma c10_2_56_5_4 : allRange 1 8 (check10ForLg1g9g2 2 56 5 4) = true := by decide +kernel
lemma c10_2_56_5_5 : allRange 1 5 (check10ForLg1g9g2 2 56 5 5) = true := by decide +kernel
lemma c10_2_56_5_6 : allRange 1 2 (check10ForLg1g9g2 2 56 5 6) = true := by decide +kernel
lemma c10_2_56_6_1 : allRange 1 14 (check10ForLg1g9g2 2 56 6 1) = true := by decide +kernel
lemma c10_2_56_6_2 : allRange 1 11 (check10ForLg1g9g2 2 56 6 2) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
