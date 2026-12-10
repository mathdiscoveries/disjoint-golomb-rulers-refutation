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

lemma c10_2_57_1_6_p3 : allRange 11 20 (check10ForLg1g9g2 2 57 1 6) = true := by decide +kernel
lemma c10_2_57_1_7_p0 : allRange 1 3 (check10ForLg1g9g2 2 57 1 7) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
