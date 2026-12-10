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

lemma c10_2_57_3_6_p0 : allRange 1 8 (check10ForLg1g9g2 2 57 3 6) = true := by decide +kernel
lemma c10_2_57_3_6_p1 : allRange 9 14 (check10ForLg1g9g2 2 57 3 6) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
