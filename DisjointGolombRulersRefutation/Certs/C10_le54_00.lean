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

lemma c10_0_52_1_2 : allRange 1 2 (check10ForLg1g9g2 0 52 1 2) = true := by decide +kernel
lemma c10_0_53_1_2 : allRange 1 8 (check10ForLg1g9g2 0 53 1 2) = true := by decide +kernel
lemma c10_0_53_1_3 : allRange 1 5 (check10ForLg1g9g2 0 53 1 3) = true := by decide +kernel
lemma c10_0_53_1_4 : allRange 1 2 (check10ForLg1g9g2 0 53 1 4) = true := by decide +kernel
lemma c10_0_53_2_3 : allRange 1 2 (check10ForLg1g9g2 0 53 2 3) = true := by decide +kernel
lemma c10_0_54_1_2 : allRange 1 14 (check10ForLg1g9g2 0 54 1 2) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
