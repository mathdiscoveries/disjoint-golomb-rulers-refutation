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

lemma c10_2_57_3_7 : allRange 1 11 (check10ForLg1g9g2 2 57 3 7) = true := by decide +kernel
lemma c10_2_57_3_8 : allRange 1 8 (check10ForLg1g9g2 2 57 3 8) = true := by decide +kernel
lemma c10_2_57_3_9 : allRange 1 5 (check10ForLg1g9g2 2 57 3 9) = true := by decide +kernel
lemma c10_2_57_3_10 : allRange 1 2 (check10ForLg1g9g2 2 57 3 10) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
